-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.ChauveZhangUnaryNeighborhoodRefutation

private def chauveZhangToUpstream {α : Type} :
    ChauveZhangSCN.Column α → D5.S1.Words.ChauveZhangUnaryNeighborhoodRefutation.Column α
  | .both x y => .both x y
  | .top x => .top x
  | .bottom y => .bottom y

private def chauveZhangFromUpstream {α : Type} :
    D5.S1.Words.ChauveZhangUnaryNeighborhoodRefutation.Column α → ChauveZhangSCN.Column α
  | .both x y => .both x y
  | .top x => .top x
  | .bottom y => .bottom y

open D5.S1.Words.ChauveZhangUnaryNeighborhoodRefutation

private theorem chauveZhangToUpstream_preserves {α : Type} [DecidableEq α]
    (columns : List (ChauveZhangSCN.Column α)) :
    topRow (columns.map chauveZhangToUpstream) = ChauveZhangSCN.topRow columns ∧
    bottomRow (columns.map chauveZhangToUpstream) = ChauveZhangSCN.bottomRow columns ∧
    cost (columns.map chauveZhangToUpstream) = ChauveZhangSCN.cost columns := by
  induction columns with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons column columns ih =>
    cases column <;> simp [chauveZhangToUpstream, topRow, bottomRow, cost,
      ChauveZhangSCN.topRow, ChauveZhangSCN.bottomRow, ChauveZhangSCN.cost,
      ih.1, ih.2.1, ih.2.2]

private theorem chauveZhangFromUpstream_preserves {α : Type} [DecidableEq α]
    (columns : Alignment α) :
    ChauveZhangSCN.topRow (columns.map chauveZhangFromUpstream) = topRow columns ∧
    ChauveZhangSCN.bottomRow (columns.map chauveZhangFromUpstream) = bottomRow columns ∧
    ChauveZhangSCN.cost (columns.map chauveZhangFromUpstream) = cost columns := by
  induction columns with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons column columns ih =>
    cases column <;> simp [chauveZhangFromUpstream, topRow, bottomRow, cost,
      ChauveZhangSCN.topRow, ChauveZhangSCN.bottomRow, ChauveZhangSCN.cost,
      ih.1, ih.2.1, ih.2.2]

private theorem chauveZhang_dlev_eq {α : Type} [DecidableEq α] (u v : List α) :
    ChauveZhangSCN.dlev u v = dlev u v := by
  unfold ChauveZhangSCN.dlev dlev
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨columns, htop, hbottom, hcost⟩
    obtain ⟨etop, ebottom, ecost⟩ := chauveZhangToUpstream_preserves columns
    exact ⟨columns.map chauveZhangToUpstream, etop.trans htop,
      ebottom.trans hbottom, ecost.trans hcost⟩
  · rintro ⟨columns, htop, hbottom, hcost⟩
    obtain ⟨etop, ebottom, ecost⟩ := chauveZhangFromUpstream_preserves columns
    exact ⟨columns.map chauveZhangFromUpstream, etop.trans htop,
      ebottom.trans hbottom, ecost.trans hcost⟩

private theorem chauveZhang_superCondensed_eq {α : Type} [DecidableEq α]
    (w : List α) (d : ℕ) :
    ChauveZhangSCN.superCondensed w d = superCondensed w d := by
  apply Set.ext
  intro x
  simp only [ChauveZhangSCN.superCondensed, ChauveZhangSCN.neighborhood,
    superCondensed, neighborhood, Set.mem_ofPred_eq, chauveZhang_dlev_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply resultSuperCondensed
  intro α _ _ n d a w hlength
  simpa only [chauveZhang_superCondensed_eq] using h α n d a w hlength
