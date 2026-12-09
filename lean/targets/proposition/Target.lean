import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.LegendreSymbol.Basic

open scoped BigOperators

/-- The first Legendre character sum in Zhang's equation (1). -/
def ZhangProblemA.firstCharacterSum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ c ∈ Finset.Ico 1 p,
    legendreSym p (((c : ℤ) ^ 3) + ((c : ℤ) ^ 2) + (c : ℤ))

/-- The quartic Legendre character sum in Zhang's equation (1). -/
def ZhangProblemA.secondCharacterSum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ b ∈ Finset.Ico 1 p,
    legendreSym p ((((b : ℤ) ^ 2) + 1) * (((b : ℤ) ^ 2) + 4 * (b : ℤ) + 1))

/-- Zhang, Some interesting number theory problems, equation (1), Problem (A). -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    haveI : Fact p.Prime := ⟨hp⟩
    legendreSym p (-1) * ZhangProblemA.firstCharacterSum p -
        ZhangProblemA.secondCharacterSum p = 2
