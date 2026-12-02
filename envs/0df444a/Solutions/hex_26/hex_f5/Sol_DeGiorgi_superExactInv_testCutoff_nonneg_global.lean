-- Prove2me | solution 1 for DeGiorgi.superExactInv_testCutoff_nonneg_global
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:13:54.189771+00:00
-- url     : https://prove2.me/submissions/a02bda52-8c6f-4215-ae37-8e1809ab6667

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε p s : ℝ}
    (hε : 0 < ε) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ x, 0 ≤ superExactTestCutoff η u ε (-(1 + p)) x := by
  intro x
  by_cases hx : x ∈ tsupport η
  · have hux_pos : 0 < u x := hu_pos x ((Metric.ball_subset_ball hs1) (hη_sub_ball hx))
    have hpow_pos : 0 < superExactShiftPow ε (-1 - p) (u x) := by
      rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := -1 - p) hε hux_pos.le]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hterm_nonneg :
        0 ≤ η x ^ 2 * superExactShiftPow ε (-1 - p) (u x) := by
      exact mul_nonneg (sq_nonneg _) hpow_pos.le
    rw [superExactTestCutoff, superExactPowerCutoff_eq_mul_shiftPow (u := u) (η := η)
      (ε := ε) (a := -(1 + p)) (x := x)]
    ring_nf
    exact hterm_nonneg
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [superExactTestCutoff, superExactPowerCutoff_eq_mul_shiftPow, hηx]
end DeGiorgi
