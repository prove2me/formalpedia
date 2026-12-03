-- Prove2me | solution 1 for HKOT23.GKKT.concentration_trace_moment_ae
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:36.19156+00:00
-- url     : https://prove2.me/submissions/9c4437f3-6f31-44ec-8e85-0060fd4b6d1c

import Mathlib
import Theorems.hex_53.hex_25.Thm_HKOT23_GKKT_bernstein_dimension_moment_ae
import Theorems.hex_52.hex_f4.Thm_HKOT23_TraceMoments_even_trace_bounds
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (hRm : Measurable (fun x => ‖A x‖))
    (B : ℝ) (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B) (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (hTm : Measurable (fun x => (Matrix.trace ((A x)^(2*p))).re))
    (a : ℝ) (ha : 320*(n:ℝ) ≤ a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < ‖A x‖} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    0 ≤ (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ) ∧
      (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ) ≤
        2*(d:ℝ)*(320*(n:ℝ)/a)^p := by
  have hm := HKOT23.GKKT.bernstein_dimension_moment_ae μ (fun x => ‖A x‖) (fun x => norm_nonneg _)
    hRm B hB n p hn hp a ha htail
  have hpInt : Integrable (fun x => ‖A x‖^(2*p)) μ := by
    apply Integrable.of_bound (hRm.pow_const (2*p)).aestronglyMeasurable ((max B 0)^(2*p))
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left _ _)) _
  have hTpos (x : Ω) : 0 ≤ (Matrix.trace ((A x)^(2*p))).re :=
    (pow_nonneg (norm_nonneg _) _).trans (HKOT23.TraceMoments.even_trace_bounds hd _ (hA x) p).1
  have hTint : Integrable (fun x => (Matrix.trace ((A x)^(2*p))).re) μ := by
    apply Integrable.mono' (hpInt.const_mul (d:ℝ)) hTm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hTpos x)]
    exact (HKOT23.TraceMoments.even_trace_bounds hd _ (hA x) p).2
  refine ⟨integral_nonneg hTpos,?_⟩
  calc
    _ ≤ ∫ x, (d:ℝ)*‖A x‖^(2*p) ∂μ := integral_mono hTint (hpInt.const_mul _) (fun x =>
      (HKOT23.TraceMoments.even_trace_bounds hd _ (hA x) p).2)
    _ = (d:ℝ)*(∫ x, ‖A x‖^(2*p) ∂μ) := integral_const_mul _ _
    _ ≤ (d:ℝ)*(2*(320*(n:ℝ)/a)^p) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring
