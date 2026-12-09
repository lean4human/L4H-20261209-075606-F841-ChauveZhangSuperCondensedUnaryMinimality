# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do unary words minimize super-condensed Levenshtein neighborhoods?

## Original statement

    For a word $w$ over a finite alphabet $\Sigma$ and a radius $d\ge 0$, let $N(w,d)=\{x\in\Sigma^*:d_{\mathrm{lev}}(x,w)\le d\}$. The super-condensed neighborhood $SCN(w,d)$ consists of the words $x\in N(w,d)$ for which no proper contiguous factor $y$ of $x$ belongs to $N(w,d)$.
    
    For every finite alphabet $\Sigma$, all nonnegative integers $n,d$, every letter $a\in\Sigma$, and every word $w\in\Sigma^*$ of length $n$, is
    $$
    |SCN(a^n,d)|\le |SCN(w,d)|,
    $$
    where $a^n$ is the word formed by repeating $a$ exactly $n$ times?

## Source or original work

    Cedric Chauve and Louxin Zhang, On the size of the neighborhoods of a word, arXiv:2505.13796v2 (3 September 2025), Section 6, p. 7, first research question, super-condensed part. The definitions are in Section 2, p. 2, equations (2.1) and (2.3).

## Definitions and assumptions

    The distance $d_{\mathrm{lev}}$ is the minimum number of single-symbol insertions, deletions and substitutions. Equivalently it is the minimum alignment cost, counting one for each unequal-symbol or symbol-gap column. A proper contiguous factor satisfies $x=pyq$ for some $p,q\in\Sigma^*$ with $p$ or $q$ nonempty. The set $\Sigma^*$ includes the empty word, and the radius may be any nonnegative integer.
