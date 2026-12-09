# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wenpeng Zhang’s Problem (A) on a direct proof of the cubic–quartic Legendre character-sum identity

## Original statement

    Give a direct elementary proof of Zhang’s equation (1) for every odd prime $p$.
    
    $$
    \left(\frac{-1}{p}\right)\sum_{c=1}^{p-1}\left(\frac{c^3+c^2+c}{p}\right)-\sum_{b=1}^{p-1}\left(\frac{(b^2+1)(b^2+4b+1)}{p}\right)=2
    $$

## Source or original work

    Wenpeng Zhang, *Some interesting number theory problems*, arXiv:2506.17235v1 (2025), §1, the corollary containing equation (1) and Problem (A), printed and PDF p. 3.

## Definitions and assumptions

    Let $p$ be any odd prime, including $p=3$. Each sum runs over the integers from $1$ through $p-1$. The Legendre symbol takes values in $\{-1,0,1\}$, with value $0$ on multiples of $p$. The Lean target states the identity. The requirement of a direct elementary argument, avoiding the fourth-power moment formulas, applies to the proof.
