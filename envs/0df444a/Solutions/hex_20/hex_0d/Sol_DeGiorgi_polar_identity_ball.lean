-- Prove2me | solution 1 for DeGiorgi.polar_identity_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:39.700738+00:00
-- url     : https://prove2.me/submissions/075bb24c-5d8d-4742-92ed-a1413555248e

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_0e.hex_21.Thm_DeGiorgi_sphere_radial_integral_ball

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : IntegrableOn (fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) R, f (s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ z in Metric.ball (0 : E) R, f z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume := by
  set g : E → ℝ := fun z => f z * ‖z‖ ^ (1 - (d : ℝ))
  have hpolar := sphere_radial_integral_ball hR hf
  rw [hpolar]
  congr 1
  ext ω
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r ⟨hr_pos, hr_lt⟩
  simp only [g, smul_eq_mul]
  have hω_norm : ‖(ω : E)‖ = 1 := by
    have hm := ω.2
    simp only [Metric.mem_sphere, dist_zero_right] at hm
    exact hm
  rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω_norm, mul_one]
  have hd_ge : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hrpow_nat : (r : ℝ) ^ (d - 1 : ℕ) * r ^ (1 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd_ge, ← Real.rpow_add hr_pos]
    norm_num
  have : r ^ (d - 1 : ℕ) * (f (r • (ω : E)) * r ^ (1 - (d : ℝ))) = f (r • (ω : E)) := by
    rw [mul_comm (f _) _, ← mul_assoc, hrpow_nat, one_mul]
  linarith
end DeGiorgi
