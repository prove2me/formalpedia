-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.dist_sphereTwoRadial_le_of_mem_badAnnulusTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:34.779887+00:00
-- url     : https://prove2.me/submissions/8c72dc3a-f793-4fc0-bfde-d7dc0aef0a25

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution {ε : ℝ} {x : E}
    (_hε : 0 ≤ ε) (hε' : ε < 2) (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    dist x (sphereTwoRadial x) ≤ ε := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε']
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  have hsub : x - (2 / ‖x‖) • x = (1 - 2 / ‖x‖) • x := by
    simp [sub_eq_add_neg, add_smul, one_smul]
  calc
    dist x (sphereTwoRadial x) = |‖x‖ - 2| := by
      rw [dist_eq_norm, sphereTwoRadial, hsub, norm_smul, Real.norm_eq_abs]
      have hmul : (1 - 2 / ‖x‖) * ‖x‖ = ‖x‖ - 2 := by
        field_simp [hx0]
      calc
        |1 - 2 / ‖x‖| * ‖x‖ = |1 - 2 / ‖x‖| * |‖x‖| := by
          rw [abs_of_nonneg (norm_nonneg _)]
        _ = |(1 - 2 / ‖x‖) * ‖x‖| := by rw [← abs_mul]
        _ = |‖x‖ - 2| := by rw [hmul]
    _ ≤ ε := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hx.1, hx.2]
end DeGiorgi.SmoothApproximationInternal
