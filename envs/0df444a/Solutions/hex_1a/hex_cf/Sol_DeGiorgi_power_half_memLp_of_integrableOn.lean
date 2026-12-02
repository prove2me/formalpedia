-- Prove2me | solution 1 for DeGiorgi.power_half_memLp_of_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:12:34.599666+00:00
-- url     : https://prove2.me/submissions/6855dab9-d22f-4c58-9741-aa750bb3453f

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u : E → ℝ} {p : ℝ}
    (hp : 0 ≤ p)
    (hu : MemW1pWitness 2 u Ω)
    (hpInt : IntegrableOn (fun x => |u x| ^ p) Ω volume) :
    MemLp (fun x => |u x| ^ (p / 2)) 2 (volume.restrict Ω) := by
  have hpow_cont : Continuous fun t : ℝ => t ^ (p / 2) := by
    exact Real.continuous_rpow_const (by linarith)
  have hmeas :
      AEStronglyMeasurable (fun x => |u x| ^ (p / 2)) (volume.restrict Ω) := by
    exact
      (hpow_cont.measurable.comp_aemeasurable
        (measurable_abs.comp_aemeasurable hu.memLp.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine (MeasureTheory.memLp_two_iff_integrable_sq hmeas).2 ?_
  simpa [IntegrableOn] using hpInt.congr (by
    filter_upwards with x
    calc
      |u x| ^ p = (|u x| ^ (p / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (|u x| ^ (p / 2)) 2]
        rw [← Real.rpow_mul]
        · congr 1
          ring
        · positivity
      _ = (|u x| ^ (p / 2)) ^ 2 := by rfl
    )
end DeGiorgi
