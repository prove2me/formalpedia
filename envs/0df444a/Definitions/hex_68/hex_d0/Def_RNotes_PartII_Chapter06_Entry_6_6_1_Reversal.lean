-- Prove2me | Definitions.hex_68.hex_d0.Def_RNotes_PartII_Chapter06_Entry_6_6_1_Reversal
-- name    : RNotes_PartII_Chapter06_Entry_6_6_1_Reversal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:34.362952+00:00
-- url     : https://prove2.me/theorems/68d0f1a3-8055-5f6e-ac61-5cacbb859696
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_6_1_Reversal
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_6_1_Reversal` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_6_1_Reversal of the rnote repository at 968ff9e5.

import Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Finite reciprocal-block reversal for Entry 6.6.1

This is the finite product normalization used to bound the shifted cleared
series in Andrews--Berndt Part II, Entry 6.6.1, printed p. 147 (PDF p. 155).
Only scalar parameters are inverted. The statement therefore also applies
when any finite product factor vanishes.
-/
namespace RNotes.PartII.Chapter06.Entry_6_6_1_Reversal
open RNotes
open scoped BigOperators

/-- Reversing the block with exponents `-m,...,0` extracts its exact
parameter power and triangular base power. No product is cancelled. -/
theorem reciprocal_block_reverse (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    Upstream.finiteQPoch (-(a⁻¹*q⁻¹^m)) q (m+1) =
      a⁻¹^(m+1)*q⁻¹^(m*(m+1)/2)*Upstream.finiteQPoch (-a) q (m+1) := by
  have h := RNotes.PartII.Chapter04.Entry_4_3_1.finiteQPoch_reverse
    (-(q/a)) q (neg_ne_zero.mpr (div_ne_zero hq ha)) hq (m+1)
  have hx : -(q/a)*q⁻¹^(m+1) = -(a⁻¹*q⁻¹^m) := by
    rw [pow_succ]
    field_simp
  have hy : q / -(q/a) = -a := by field_simp
  have he : (m+1)*((m+1)+1)/2 = m*(m+1)/2+(m+1) := by
    have hh : (m+1)*((m+1)+1) = m*(m+1)+(m+1)*2 := by ring
    rw [hh]
    exact Nat.add_mul_div_right _ _ (by norm_num)
  rw [hx, hy, neg_neg, he] at h
  rw [h, pow_add, div_pow]
  have hc : q^(m+1)*q⁻¹^(m+1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ = (q^(m+1)*q⁻¹^(m+1))*
      (a⁻¹^(m+1)*q⁻¹^(m*(m+1)/2)*Upstream.finiteQPoch (-a) q (m+1)) := by ring
    _ = _ := by rw [hc, one_mul]

/-- A single factor is bounded after reflecting its exponent. This estimate
uses only scalar positivity and includes every possible zero of the factor. -/
private theorem block_factor_bound (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (n L k : ℕ) (hk : k < L) :
    ‖1 - (-(q^(n+1)/(a*q^L)))*q^k‖ ≤
      ((1+‖a‖)*‖a‖⁻¹)*‖q‖⁻¹^(L-1-k) := by
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hp : 0 < ‖q‖^L := pow_pos hr L
  have hpow1 : ‖q‖^L ≤ ‖q‖^(k+1) :=
    pow_le_pow_of_le_one (le_of_lt hr) (le_of_lt hq) (by omega)
  have hpow2 : ‖q‖^(n+1+k) ≤ ‖q‖^(k+1) :=
    pow_le_pow_of_le_one (le_of_lt hr) (le_of_lt hq) (by omega)
  have he : ‖q‖⁻¹^(L-1-k)*‖q‖^L = ‖q‖^(k+1) := by
    have hL : L = (L-1-k)+(k+1) := by omega
    conv_lhs => rhs; rw [hL, pow_add]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hr), one_pow, one_mul]
  calc
    _ ≤ 1 + ‖q^(n+1)/(a*q^L)*q^k‖ := by
      simpa only [sub_neg_eq_add, neg_mul, norm_one] using
        norm_add_le (1 : ℂ) (q^(n+1)/(a*q^L)*q^k)
    _ = 1 + (‖q‖^(n+1+k)*‖a‖⁻¹)/‖q‖^L := by
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, pow_add]
      field_simp
      simp only [pow_add, pow_one]
    _ ≤ ((1+‖a‖)*‖a‖⁻¹)*‖q‖⁻¹^(L-1-k) := by
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [mul_assoc, he, add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hp)]
      calc
        _ ≤ ‖q‖^(k+1) + ‖q‖^(k+1)*‖a‖⁻¹ :=
          add_le_add hpow1 (mul_le_mul_of_nonneg_right hpow2 (inv_nonneg.mpr (le_of_lt hA)))
        _ = _ := by field_simp; ring

/-- The finite reciprocal block in the shifted series has a uniform Gaussian
bound. The deliberately larger exponent avoids natural-number subtraction
in the downstream remainder estimate. -/
theorem reciprocal_block_norm_bound (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (N n : ℕ) :
    ‖Upstream.finiteQPoch (-(q^(n+1)/(a*q^(2*N)))) q (2*N)‖ ≤
      ((1+‖a‖)*‖a‖⁻¹)^(2*N)*‖q‖⁻¹^(2*N^2) := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hrinv : 1 ≤ ‖q‖⁻¹ := (one_le_inv₀ hr).mpr (le_of_lt hq)
  have hc : 0 ≤ (1+‖a‖)*‖a‖⁻¹ := by positivity
  rw [finiteQPoch_eq_prod_range, norm_prod]
  calc
    _ ≤ ∏ k ∈ Finset.range (2*N),
        (((1+‖a‖)*‖a‖⁻¹)*‖q‖⁻¹^(2*N-1-k)) := by
      apply Finset.prod_le_prod
      · intro k hk; exact norm_nonneg _
      · intro k hk
        exact block_factor_bound a q ha hq0 hq n (2*N) k (Finset.mem_range.mp hk)
    _ = ((1+‖a‖)*‖a‖⁻¹)^(2*N)*‖q‖⁻¹^(∑ k ∈ Finset.range (2*N), k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_range_reflect (fun k => ‖q‖⁻¹^k) (2*N), ← Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc _)
      apply pow_le_pow_right₀ hrinv
      have hs := Finset.sum_range_id_mul_two (2*N)
      have ht : 2*N-1 ≤ 2*N := Nat.sub_le _ _
      nlinarith

end RNotes.PartII.Chapter06.Entry_6_6_1_Reversal


