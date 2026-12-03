-- Prove2me | solution 2 for HKOT23.TraceMoments.operator_tail_of_integrable_trace_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:34.099661+00:00
-- url     : https://prove2.me/submissions/34881651-51ba-4f0d-ab6f-c4f8b6e0d633

import Mathlib
import Theorems.hex_52.hex_f4.Thm_HKOT23_TraceMoments_even_trace_bounds
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.TraceMoments
end HKOT23.TraceMoments
open HKOT23.TraceMoments

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (p : ℕ) (hI : Integrable (fun x => (Matrix.trace ((A x)^(2*p))).re) μ)
    (t : ℝ) (ht : 0 < t) :
    μ.real {x | t < ‖A x‖} ≤ (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ)/t^(2*p) := by
  have hpos (x : Ω) : 0 ≤ (Matrix.trace ((A x)^(2*p))).re :=
    (pow_nonneg (norm_nonneg _) _).trans (HKOT23.TraceMoments.even_trace_bounds hd _ (hA x) p).1
  have hsubset : {x | t < ‖A x‖} ⊆ {x | t^(2*p) ≤ (Matrix.trace ((A x)^(2*p))).re} := by
    intro x hx
    exact (pow_le_pow_left₀ ht.le hx.le _).trans (HKOT23.TraceMoments.even_trace_bounds hd _ (hA x) p).1
  calc
    _ ≤ μ.real {x | t^(2*p) ≤ (Matrix.trace ((A x)^(2*p))).re} :=
      measureReal_mono hsubset (measure_ne_top μ _)
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos ht _)).mpr
      simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpos) hI (t^(2*p))
