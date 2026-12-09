import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-- An alignment column contains two symbols or one symbol and one gap. -/
inductive ChauveZhangSCN.Column (α : Type)
  | both (x y : α)
  | top (x : α)
  | bottom (y : α)

/-- The top row after removing gaps. -/
def ChauveZhangSCN.topRow {α : Type} : List (Column α) → List α
  | [] => []
  | .both x _ :: columns => x :: topRow columns
  | .top x :: columns => x :: topRow columns
  | .bottom _ :: columns => topRow columns

/-- The bottom row after removing gaps. -/
def ChauveZhangSCN.bottomRow {α : Type} : List (Column α) → List α
  | [] => []
  | .both _ y :: columns => y :: bottomRow columns
  | .top _ :: columns => bottomRow columns
  | .bottom y :: columns => y :: bottomRow columns

/-- A mismatch or a gap contributes one unit to the alignment cost. -/
def ChauveZhangSCN.cost {α : Type} [DecidableEq α] : List (Column α) → ℕ
  | [] => 0
  | .both x y :: columns => (if x = y then 0 else 1) + cost columns
  | .top _ :: columns => 1 + cost columns
  | .bottom _ :: columns => 1 + cost columns

/-- Levenshtein distance in the minimum-alignment-cost form of Section 2. -/
noncomputable def ChauveZhangSCN.dlev {α : Type} [DecidableEq α] (u v : List α) : ℕ :=
  sInf {c | ∃ alignment : List (Column α),
    topRow alignment = u ∧ bottomRow alignment = v ∧ cost alignment = c}

/-- The Levenshtein neighborhood in equation (2.1). -/
def ChauveZhangSCN.neighborhood {α : Type} [DecidableEq α]
    (w : List α) (d : ℕ) : Set (List α) :=
  {x | dlev x w ≤ d}

/-- Equation (2.3), retaining the words with no proper contiguous factor in the neighborhood. -/
def ChauveZhangSCN.superCondensed {α : Type} [DecidableEq α]
    (w : List α) (d : ℕ) : Set (List α) :=
  {x ∈ neighborhood w d | ∀ y, y <:+: x → y ≠ x → y ∉ neighborhood w d}

/-- The super-condensed half of the unary minimality question in Section 6. -/
def wishpool_target_prop : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (n d : ℕ) (a : α) (w : List α),
    w.length = n →
      (ChauveZhangSCN.superCondensed (List.replicate n a) d).ncard ≤
        (ChauveZhangSCN.superCondensed w d).ncard
