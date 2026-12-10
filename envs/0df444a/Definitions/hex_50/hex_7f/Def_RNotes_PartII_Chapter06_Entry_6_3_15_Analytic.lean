-- Prove2me | Definitions.hex_50.hex_7f.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Analytic
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:46:22.043816+00:00
-- url     : https://prove2.me/theorems/507f2647-e7a9-5c40-bedb-287d33348598
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Analytic
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Analytic of the rnote repository at 968ff9e5.

import Definitions.hex_8a.hex_b3.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Certificate
import Definitions.hex_bf.hex_06.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Iteration

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The actual product-tail recurrence behind Entry 6.3.15

The finite local polynomial certificate is multiplied by genuine infinite
tails and summed over finite ranges. Their proved endpoint limits give the
parameter recurrence without an interchange of finite-window limits.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Analytic
open RNotes Filter Entry_6_3_15_Certificate
open Entry_6_6_1_Certificate (leftTail rightTail thetaProduct)
open Entry_6_6_1_Analytic (leftTail_tendsto rightTail_tendsto)
open scoped BigOperators Topology

/-- The true cleared summand with base-q-squared complementary tails. -/
noncomputable def continuedTerm (a q : ℂ) (n : ℕ) :=
  oddPrefix q n*(q^2)^n*leftTail a (q^2) n*rightTail a (q^2) n

/-- The actual infinite series of complementary-tail terms. -/
noncomputable def continuedSeries (a q : ℂ) := ∑' n,continuedTerm a q n

/-- The limiting odd Euler product. -/
noncomputable def oddProduct (q : ℂ) := qPochhammerInfinity q (q^2)

/-- The telescope's boundary contains the odd prefix and both genuine tails. -/
noncomputable def boundaryTerm (a q : ℂ) (n : ℕ) :=
  (a+(q^2)^n)*oddPrefix q n*leftTail a (q^2) n*rightTail a (q^2) n

/-- Squaring preserves the open base disk. -/
theorem norm_sq_lt (q : ℂ) (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)

/-- The infinite-tail version of the finite-window local certificate.
No tail, linear factor, or product multiplying the series is cancelled. -/
theorem termwise_certificate (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    continuedTerm a q n-a^3*q^3*continuedTerm (a*q^2) q n=
      (1-a*q)*(boundaryTerm a q n-boundaryTerm a q (n+1)) := by
  unfold continuedTerm boundaryTerm
  rw [Entry_6_3_11_Certificate.leftTail_parameter_shift,
    Entry_6_3_11_Certificate.rightTail_parameter_shift a (q^2) ha (norm_sq_lt q hq) (pow_ne_zero _ hq0),
    oddPrefix_succ,Entry_6_6_1_Certificate.leftTail_split a (q^2) (norm_sq_lt q hq) n,
    Entry_6_6_1_Certificate.rightTail_split a (q^2) (norm_sq_lt q hq) n]
  rw [pow_succ]
  field_simp [ha]
  ring

/-- The initial boundary is the source-family product coefficient. -/
theorem boundaryTerm_zero (a q : ℂ) : boundaryTerm a q 0=thetaProduct a (q^2) := by
  simp only [boundaryTerm,oddPrefix,Upstream.finiteQPoch_zero,pow_zero,mul_one,
    thetaProduct,leftTail,rightTail]
  ring_nf

/-- Finite summation of the local certificate retains both boundary terms. -/
theorem finite_telescope (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    (∑ n ∈ Finset.range N, (continuedTerm a q n-a^3*q^3*continuedTerm (a*q^2) q n))=
      (1-a*q)*(thetaProduct a (q^2)-boundaryTerm a q N) := by
  simp_rw [termwise_certificate a q ha hq hq0]
  rw [← Finset.mul_sum,Finset.sum_range_sub',boundaryTerm_zero]

/-- Odd prefixes converge to the corresponding Euler product. -/
theorem oddPrefix_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (oddPrefix q) atTop (𝓝 (oddProduct q)) :=
  tendsto_finiteQPoch_atTop q (q^2) (norm_sq_lt q hq)

/-- Convergent product coefficients are bounded; their geometric weight
proves absolute summability for every parameter, even at product zeros. -/
theorem continuedTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) : Summable (continuedTerm a q) := by
  have h2 := norm_sq_lt q hq
  have ht := ((oddPrefix_tendsto q hq).mul (leftTail_tendsto a (q^2) h2)).mul
    (rightTail_tendsto a (q^2) h2)
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  apply ((summable_geometric_of_lt_one (norm_nonneg (q^2)) h2).mul_left C).of_norm_bounded
  intro n
  have hb := hC _ ⟨n,rfl⟩
  calc
    ‖continuedTerm a q n‖ = ‖oddPrefix q n*leftTail a (q^2) n*rightTail a (q^2) n‖*‖q^2‖^n := by
      simp only [continuedTerm,norm_mul,norm_pow]
      ring
    _ ≤ C*‖q^2‖^n := mul_le_mul_of_nonneg_right hb (by positivity)

/-- The boundary tends to `a` times the odd Euler product, rather than zero. -/
theorem boundaryTerm_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (boundaryTerm a q) atTop (𝓝 (a*oddProduct q)) := by
  have h2 := norm_sq_lt q hq
  have ht := ((((tendsto_const_nhds (x:=a)).add
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2)).mul (oddPrefix_tendsto q hq)).mul
    (leftTail_tendsto a (q^2) h2)).mul (rightTail_tendsto a (q^2) h2)
  first | exact ht
        | (have hsimpa_aux := ht; simp only [boundaryTerm, add_zero, mul_one] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := ht; simp only [boundaryTerm, add_zero, mul_one] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta boundaryTerm; simpa only [boundaryTerm, add_zero, mul_one] using ht)
        | (delta add_zero; simpa only [boundaryTerm, add_zero, mul_one] using ht)
        | (delta mul_one; simpa only [boundaryTerm, add_zero, mul_one] using ht)
        | simpa only [boundaryTerm, add_zero, mul_one] using ht

/-- The genuine analytic recurrence follows by uniqueness of the finite-sum limit. -/
theorem continuedSeries_recurrence (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    continuedSeries a q-a^3*q^3*continuedSeries (a*q^2) q=
      (1-a*q)*(thetaProduct a (q^2)-a*oddProduct q) := by
  have h1 := continuedTerm_summable a q hq
  have h2 := (continuedTerm_summable (a*q^2) q hq).mul_left (a^3*q^3)
  have ht := (h1.sub h2).hasSum.tendsto_sum_nat
  rw [h1.tsum_sub h2,tsum_mul_left] at ht
  apply tendsto_nhds_unique ht
  exact (((tendsto_const_nhds (x:=thetaProduct a (q^2))).sub
    (boundaryTerm_tendsto a q hq)).const_mul (1-a*q)).congr'
      (Filter.Eventually.of_forall fun N => (finite_telescope a q ha hq hq0 N).symm)

/-- Product transport under the parameter shift is multiplicative and retains its zeros. -/
theorem thetaProduct_shift (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    a*thetaProduct (a*q^2) (q^2)=thetaProduct a (q^2) :=
  Entry_6_3_11_Iteration.thetaProduct_shift a (q^2) ha (norm_sq_lt q hq) (pow_ne_zero _ hq0)

end RNotes.PartII.Chapter06.Entry_6_3_15_Analytic


