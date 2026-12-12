import Mathlib
import Target

open Finset

namespace ZhangProof

variable (p : ℕ) [Fact p.Prime]

private theorem quadratic_count (hp : p ≠ 2) (a b c : ZMod p) (ha : a ≠ 0) :
    (∑ x : ZMod p, if a * x ^ 2 + b * x + c = 0 then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (b ^ 2 - 4 * a * c) + 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact Ring.two_ne_zero hchar
  have hm : 2 * a ≠ 0 := mul_ne_zero htwo ha
  let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ (2 * a) hm).trans (Equiv.addRight b)
  have h (x : ZMod p) :
      (e x) ^ 2 - (b ^ 2 - 4 * a * c) = (2 * a) * 2 * (a * x ^ 2 + b * x + c) := by
    change (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) = _
    ring
  calc
    _ = ∑ x : ZMod p, if (e x) ^ 2 = b ^ 2 - 4 * a * c then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro x _
      have hiff : (e x) ^ 2 = b ^ 2 - 4 * a * c ↔ a * x ^ 2 + b * x + c = 0 := by
        rw [← sub_eq_zero, h x, mul_eq_zero]
        simp [hm, htwo]
      simp only [hiff]
    _ = ∑ y : ZMod p, if y ^ 2 = b ^ 2 - 4 * a * c then (1 : ℤ) else 0 :=
      Equiv.sum_comp e (fun y => if y ^ 2 = b ^ 2 - 4 * a * c then (1 : ℤ) else 0)
    _ = _ := by
      rw [← quadraticChar_card_sqrts hchar]
      rw [Set.toFinset_ofPred, ← sum_filter]
      simp

private theorem linear_count (b c : ZMod p) (hb : b ≠ 0) :
    (∑ x : ZMod p, if b * x + c = 0 then (1 : ℤ) else 0) = 1 := by
  let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ b hb).trans (Equiv.addRight c)
  change (∑ x, if e x = 0 then (1 : ℤ) else 0) = 1
  rw [e.sum_comp (fun y => if y = 0 then (1 : ℤ) else 0)]
  simp

private def cubic (x : ZMod p) : ZMod p := x ^ 3 + x ^ 2 + x

private def quartic (x : ZMod p) : ZMod p := (x ^ 2 + 1) * (x ^ 2 + 4 * x + 1)

private theorem all_sums (hp : p ≠ 2) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (quartic p x)) =
      quadraticChar (ZMod p) (-1) * (∑ x : ZMod p, quadraticChar (ZMod p) (cubic p x)) - 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  let terms (x u : ZMod p) : ℤ := if u ^ 2 + x ^ 2 * u + (x - 1) ^ 2 = 0 then 1 else 0
  have hx (x : ZMod p) : (∑ u, terms x u) =
      quadraticChar (ZMod p) (quartic p (x - 1)) + 1 := by
    unfold terms
    have he : (x ^ 2) ^ 2 - 4 * 1 * (x - 1) ^ 2 = quartic p (x - 1) := by
      unfold quartic
      ring
    have hq := quadratic_count p hp 1 (x ^ 2) ((x - 1) ^ 2) one_ne_zero
    rw [he] at hq
    simpa only [one_mul] using hq
  have hu (u : ZMod p) : (∑ x, terms x u) =
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (cubic p u) +
        1 - (if u = -1 then 1 else 0) := by
    have hs (x : ZMod p) : u ^ 2 + x ^ 2 * u + (x - 1) ^ 2 =
        (u + 1) * x ^ 2 + (-2) * x + (u ^ 2 + 1) := by ring
    unfold terms
    simp_rw [hs]
    by_cases h : u = -1
    · subst u
      have hc : cubic p (-1) = -1 := by unfold cubic; ring
      rw [hc, ite_eq_left rfl]
      simp only [neg_add_cancel, zero_mul, zero_add]
      rw [linear_count p (-2) ((-1) ^ 2 + 1) (neg_ne_zero.mpr htwo)]
      rw [← map_mul, neg_mul_neg, one_mul, map_one]
      norm_num
    · have hlead : u + 1 ≠ 0 := by
        intro hzero
        apply h
        linear_combination hzero
      rw [quadratic_count p hp (u + 1) (-2) (u ^ 2 + 1) hlead, ite_eq_right h, sub_zero]
      have hd : (-2 : ZMod p) ^ 2 - 4 * (u + 1) * (u ^ 2 + 1) =
          2 ^ 2 * ((-1) * cubic p u) := by
        unfold cubic
        ring
      rw [hd, map_mul, quadraticChar_sq_one' htwo, one_mul, map_mul]
  have hsum := sum_comm (f := terms) (s := (univ : Finset (ZMod p))) (t := univ)
  simp_rw [hx, hu, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  have shift : (∑ x : ZMod p, quadraticChar (ZMod p) (quartic p (x - 1))) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (quartic p x) :=
    by
      simp_rw [show ∀ x : ZMod p, x - 1 = Equiv.addRight (-1 : ZMod p) x from fun x => sub_eq_add_neg x 1]
      exact
        Equiv.sum_comp (Equiv.addRight (-1 : ZMod p)) (fun x => quadraticChar (ZMod p) (quartic p x))
  rw [shift] at hsum
  simp only [sum_ite_eq', mem_univ, ite_true] at hsum
  omega

private theorem field_sum (f : ZMod p → ℤ) :
    (∑ x : ZMod p, f x) = ∑ j ∈ range p, f (j : ZMod p) := by
  have hfin (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (p+1) i)).symm
  rw [← (ZMod.finEquiv p).toEquiv.sum_comp f]
  change (∑ i : Fin p, f (ZMod.finEquiv p i)) = _
  simp_rw [hfin]
  exact Fin.sum_univ_eq_sum_range (fun j => f (j : ZMod p)) p

private theorem remove_zero (f : ℕ → ℤ) :
    (∑ j ∈ range p, f j) = f 0 + ∑ j ∈ Ico 1 p, f j := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← sum_erase_add _ _ (mem_range.mpr hp)]
  have hs : (range p).erase 0 = Ico 1 p := by ext j; simp; omega
  rw [hs, add_comm]

theorem identity (hp : p ≠ 2) :
    legendreSym p (-1) * ZhangProblemA.firstCharacterSum p -
        ZhangProblemA.secondCharacterSum p = 2 := by
  have h := all_sums p hp
  rw [field_sum p, field_sum p, remove_zero p, remove_zero p] at h
  simp only [Nat.cast_zero, cubic, quartic, zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, mul_zero, one_mul, map_one, MulChar.map_zero] at h
  unfold ZhangProblemA.firstCharacterSum ZhangProblemA.secondCharacterSum legendreSym
  push_cast
  omega

end ZhangProof
