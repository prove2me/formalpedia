-- Prove2me | solution 1 for HKOT23.TraceMoments.operator_tail_of_integrable_trace_moment
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:36:32.625101+00:00
-- url     : https://prove2.me/submissions/2e33948e-66ec-458e-a853-c96cc744b467

import Mathlib
import Theorems.hex_52.hex_f4.Thm_HKOT23_TraceMoments_even_trace_bounds

set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
open HKOT23.TraceMoments

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (p : ℕ) (hI : Integrable (fun x => (Matrix.trace ((A x)^(2*p))).re) μ)
    (t : ℝ) (ht : 0 < t) :
    μ.real {x | t < ‖A x‖} ≤ (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ)/t^(2*p) := by
  let f : Ω → ℝ := fun x => (Matrix.trace ((A x) ^ (2 * p))).re
  have htrace : ∀ x, ‖A x‖ ^ (2 * p) ≤ f x := fun x =>
    (even_trace_bounds hd (A x) (hA x) p).1
  have hnonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x =>
    (pow_nonneg (norm_nonneg (A x)) (2 * p)).trans (htrace x)
  have hsubset : {x | t < ‖A x‖} ⊆ {x | t ^ (2 * p) ≤ f x} := by
    intro x hx
    exact (pow_le_pow_left₀ ht.le hx.le (2 * p)).trans (htrace x)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hI (t ^ (2 * p))
  apply (le_div_iff₀ (pow_pos ht (2 * p))).2
  calc
    μ.real {x | t < ‖A x‖} * t ^ (2 * p)
        ≤ μ.real {x | t ^ (2 * p) ≤ f x} * t ^ (2 * p) :=
      mul_le_mul_of_nonneg_right (measureReal_mono hsubset) (pow_nonneg ht.le (2 * p))
    _ = t ^ (2 * p) * μ.real {x | t ^ (2 * p) ≤ f x} := mul_comm _ _
    _ ≤ ∫ x, f x ∂μ := hmarkov
