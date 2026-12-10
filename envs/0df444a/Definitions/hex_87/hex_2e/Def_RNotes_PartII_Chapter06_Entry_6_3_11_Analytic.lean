-- Prove2me | Definitions.hex_87.hex_2e.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Analytic
-- name    : RNotes_PartII_Chapter06_Entry_6_3_11_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:44:35.76715+00:00
-- url     : https://prove2.me/theorems/872e6aff-dc34-5827-b1d3-55437d7be5d6
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_11_Analytic
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_11_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_11_Analytic of the rnote repository at 968ff9e5.

import Definitions.hex_3b.hex_af.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Certificate

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The analytic recurrence of Entry 6.3.11

The odd numerator prefixes converge to `(q;q²)_infinity`; both complementary
tails converge to one. Their bounded product times `q^n` is summable. These
limits convert the exact finite certificate into the parameter recurrence,
without any quotient regularity assumptions.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_11_Analytic
open RNotes Filter Entry_6_3_11_Certificate
open Entry_6_6_1_Certificate (leftTail rightTail thetaProduct)
open Entry_6_6_1_Analytic (leftTail_tendsto rightTail_tendsto)
open scoped Topology

/-- The source odd-prefix sequence has its actual infinite-product limit. -/
theorem oddPrefix_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (oddPrefix q) atTop (𝓝 (oddProduct q)) := by
  apply tendsto_finiteQPoch_atTop
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

/-- Boundedness of the convergent numerator and tail factors gives absolute
summability, including zeros of either parameter-dependent product. -/
theorem continuedLeftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (continuedLeftTerm a q) := by
  have ht := ((oddPrefix_tendsto q hq).mul (leftTail_tendsto a q hq)).mul
    (rightTail_tendsto a q hq)
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_norm_bounded
  intro n
  have hb := hC _ ⟨n,rfl⟩
  calc
    ‖continuedLeftTerm a q n‖ = ‖oddPrefix q n*leftTail a q n*rightTail a q n‖*‖q‖^n := by
      simp only [continuedLeftTerm,norm_mul,norm_pow]
      ring
    _ ≤ C*‖q‖^n := mul_le_mul_of_nonneg_right hb (by positivity)

/-- The certificate has a nonzero boundary in general: `a*(q;q²)_infinity`.
It is this endpoint, rather than zero, that supplies the correction term. -/
theorem certificate_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (certificate a q) atTop (𝓝 (a*oddProduct q)) := by
  have ht := ((((tendsto_const_nhds (x := a)).add
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).mul
    (oddPrefix_tendsto q hq)).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq)
  first | exact ht
        | (have hsimpa_aux := ht; simp only [certificate, add_zero, mul_one] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := ht; simp only [certificate, add_zero, mul_one] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta certificate; simpa only [certificate, add_zero, mul_one] using ht)
        | (delta add_zero; simpa only [certificate, add_zero, mul_one] using ht)
        | (delta mul_one; simpa only [certificate, add_zero, mul_one] using ht)
        | simpa only [certificate, add_zero, mul_one] using ht

/-- The local polynomial certificate and its proved endpoint give the
actual first-order recurrence, valid even when the clearing product is zero. -/
theorem continuedLeftSeries_recurrence (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    continuedLeftSeries a q+a^2*q*continuedLeftSeries (a*q) q =
      thetaProduct a q-a*oddProduct q := by
  have h1 := continuedLeftTerm_summable a q hq
  have h2 := (continuedLeftTerm_summable (a*q) q hq).mul_left (a^2*q)
  have ht := (h1.add h2).hasSum.tendsto_sum_nat
  rw [h1.tsum_add h2,tsum_mul_left] at ht
  change Tendsto _ atTop (𝓝 (continuedLeftSeries a q+a^2*q*continuedLeftSeries (a*q) q)) at ht
  apply tendsto_nhds_unique ht
  exact ((tendsto_const_nhds (x := thetaProduct a q)).sub
    (certificate_tendsto a q hq)).congr' (Filter.Eventually.of_forall fun N =>
      (sum_range_certificate a q ha hq hq0 N).symm)

end RNotes.PartII.Chapter06.Entry_6_3_11_Analytic


