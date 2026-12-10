-- Prove2me | Definitions.hex_32.hex_b2.Def_RNotes_PartII_Chapter06_Entry_6_6_1_Analytic
-- name    : RNotes_PartII_Chapter06_Entry_6_6_1_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:42:39.71217+00:00
-- url     : https://prove2.me/theorems/32b2e62e-5284-5d96-8e6b-a61a496e1a98
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_6_1_Analytic
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_6_1_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_6_1_Analytic of the rnote repository at 968ff9e5.

import Definitions.hex_99.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_6_1_Certificate
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Analytic passage in the Entry 6.6.1 certificate

The finite numerator tends to one by its Euler-prefix quotient, whose
Euler denominator is nonzero throughout the q-disk. Complementary infinite
tails tend to one by continuity at zero. Boundedness of these convergent
sequences gives a geometric majorant for the cleared summands, without
requiring either parameter-dependent infinite product to be nonzero.
-/

namespace RNotes.PartII.Chapter06.Entry_6_6_1_Analytic
open RNotes Filter Entry_6_6_1_Certificate
open scoped Topology

/-- The sum of the actual complementary-tail summands. -/
noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n, continuedLeftTerm a q n

/-- The finite numerator is the ratio of two ordinary Euler prefixes.
Only these Euler products are inverted, and they are nonzero on the disk. -/
theorem finiteNumerator_eq_quotient (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    finiteNumerator q n =
      Upstream.finiteQPoch q q (n+n)/Upstream.finiteQPoch q q n := by
  rw [finiteQPoch_add]
  have he := finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
  unfold finiteNumerator
  rw [show q*q^n = q^(n+1) by rw [pow_succ']]
  exact (mul_div_cancel_left₀ _ he).symm

/-- Both Euler prefixes tend to the same nonzero Euler product. -/
theorem finiteNumerator_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (finiteNumerator q) atTop (𝓝 1) := by
  have ht := tendsto_finiteQPoch_atTop q q hq
  have he := qPochhammerInfinity_ne_zero_of_finiteQPoch q q hq
    (finiteQPoch_ne_zero_of_norm_lt_one q q hq hq)
  have hn : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have h := (ht.comp hn).div ht he
  rw [div_self he] at h
  change Tendsto (fun n => Upstream.finiteQPoch q q (n+n)/Upstream.finiteQPoch q q n)
    atTop (𝓝 1) at h
  simpa only [← finiteNumerator_eq_quotient q hq] using h

/-- A geometrically shifted product tail approaches the empty product.
Continuity supplies this even if an earlier factor of the full product is zero. -/
theorem shiftedTail_tendsto (x q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => qPochhammerInfinity (x*q^(n+1)) q) atTop (𝓝 1) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul x
  have hc := (RNotes.PartII.Chapter04.Entry_4_2_1.continuous_aqPochhammerInfinity q hq).continuousAt (x := x*0)
  have h := hc.tendsto.comp ht
  simpa [Function.comp_def, qPochhammerInfinity, qPochhammerFactor, pow_succ, mul_assoc] using h

/-- The first complementary tail tends to one for every complex parameter. -/
theorem leftTail_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (leftTail a q) atTop (𝓝 1) := by
  first | exact shiftedTail_tendsto (-a) q hq
        | (have hsimpa_aux := shiftedTail_tendsto (-a) q hq; simp only [leftTail, neg_mul] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := shiftedTail_tendsto (-a) q hq; simp only [leftTail, neg_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta leftTail; simpa only [leftTail, neg_mul] using shiftedTail_tendsto (-a) q hq)
        | (delta neg_mul; simpa only [leftTail, neg_mul] using shiftedTail_tendsto (-a) q hq)
        | simpa only [leftTail, neg_mul] using shiftedTail_tendsto (-a) q hq

/-- The reciprocal-parameter complementary tail also tends to one. -/
theorem rightTail_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rightTail a q) atTop (𝓝 1) := by
  convert shiftedTail_tendsto (-a⁻¹) q hq using 1 <;> (try rfl)
  funext n
  unfold rightTail
  congr 1
  ring

/-- The cleared coefficient after removing its explicit geometric power. -/
noncomputable def boundedCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  finiteNumerator q n*leftTail a q n*rightTail a q n

/-- The coefficient multiplying `q^n` tends to one; this is stronger than
the boundedness needed for absolute convergence of the cleared row. -/
theorem boundedCoefficient_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (boundedCoefficient a q) atTop (𝓝 1) := by
  first | exact ((finiteNumerator_tendsto q hq).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq)
        | (have hsimpa_aux := ((finiteNumerator_tendsto q hq).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq); simp only [boundedCoefficient, one_mul] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := ((finiteNumerator_tendsto q hq).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq); simp only [boundedCoefficient, one_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta boundedCoefficient; simpa only [boundedCoefficient, one_mul] using ((finiteNumerator_tendsto q hq).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq))
        | (delta one_mul; simpa only [boundedCoefficient, one_mul] using ((finiteNumerator_tendsto q hq).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq))
        | simpa only [boundedCoefficient, one_mul] using ((finiteNumerator_tendsto q hq).mul (leftTail_tendsto a q hq)).mul (rightTail_tendsto a q hq)

/-- Bounded coefficients times a geometric sequence are summable. This
proof makes no assumption about either parameter-dependent product. -/
theorem continuedLeftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (continuedLeftTerm a q) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _
    (boundedCoefficient_tendsto a q hq)).exists_norm_le
  have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  apply hs.of_norm_bounded
  intro n
  have hb := hC _ ⟨n,rfl⟩
  calc
    ‖continuedLeftTerm a q n‖ = ‖boundedCoefficient a q n‖*‖q‖^n := by
      unfold continuedLeftTerm boundedCoefficient
      simp only [norm_mul, norm_pow]
      ring
    _ ≤ C*‖q‖^n := mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg q) n)

/-- The moving certificate boundary approaches the explicit scalar term.
All three product factors tend to one, including at product-zero parameters. -/
theorem certificate_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (certificate a q) atTop (𝓝 (a*(1+a*q))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hl := (leftTail_tendsto a q hq).comp (tendsto_add_atTop_nat 1)
  have h := (((((tendsto_const_nhds (x := 1+a*q)).mul ((tendsto_const_nhds (x := a)).add hp)).mul
    (finiteNumerator_tendsto q hq)).mul hl).mul (rightTail_tendsto a q hq))
  first | exact h
        | (have hsimpa_aux := h; simp only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := h; simp only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta Function.comp_def; simpa only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] using h)
        | (delta certificate; simpa only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] using h)
        | (delta add_zero; simpa only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] using h)
        | (delta mul_one; simpa only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] using h)
        | simpa only [Function.comp_def, certificate, add_zero, mul_one, mul_comm a (1+a*q)] using h

/-- Passing to the limit in the exact finite certificate gives the
inhomogeneous parameter-shift recurrence. The only excluded products are
Euler prefixes; parameter-dependent product zeros remain included. -/
theorem continuedLeftSeries_recurrence (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    continuedLeftSeries a q+a^3*q^3*continuedLeftSeries (a*q^2) q =
      thetaProduct a q-a*(1+a*q) := by
  have hs := (continuedLeftTerm_summable a q hq).add
    ((continuedLeftTerm_summable (a*q^2) q hq).mul_left (a^3*q^3))
  have ht := hs.hasSum.tendsto_sum_nat
  rw [(continuedLeftTerm_summable a q hq).tsum_add
    ((continuedLeftTerm_summable (a*q^2) q hq).mul_left (a^3*q^3))] at ht
  simp only [tsum_mul_left] at ht
  change Tendsto _ atTop (𝓝 (continuedLeftSeries a q +
    a^3*q^3*continuedLeftSeries (a*q^2) q)) at ht
  apply tendsto_nhds_unique ht
  have hr := (tendsto_const_nhds (x := thetaProduct a q)).sub (certificate_tendsto a q hq)
  exact hr.congr' (Filter.Eventually.of_forall fun n =>
    (sum_range_certificate a q ha hq hq0 n).symm)

end RNotes.PartII.Chapter06.Entry_6_6_1_Analytic


