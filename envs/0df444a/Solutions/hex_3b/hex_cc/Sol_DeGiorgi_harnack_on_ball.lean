-- Prove2me | solution 1 for DeGiorgi.harnack_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:08.007878+00:00
-- url     : https://prove2.me/submissions/46097b99-5ad0-49e6-8fb9-8d54a2f336c6

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_3a.hex_d5.Thm_DeGiorgi_affine_preimage_ball_mul
import Theorems.hex_1c.hex_9b.Thm_DeGiorgi_essInf_rescale_halfBall
import Theorems.hex_4e.hex_f6.Thm_DeGiorgi_essSup_rescale_halfBall
import Theorems.hex_03.hex_06.Thm_DeGiorgi_harnack
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_dd.hex_bc.Thm_DeGiorgi_rescaleToUnitBall_isSolution
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hsol : IsSolution A.1 u) :
    essSup u (ballMeasure x₀ (R / 2 : ℝ)) ≤
      Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf u (ballMeasure x₀ (R / 2 : ℝ)) := by
  let uR : E → ℝ := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u
  let AR : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1) :=
    rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A
  have hu_posR : ∀ z ∈ Metric.ball (0 : E) 1, 0 < uR z := by
    intro z hz
    have hz_ball :
        x₀ + R • z ∈ Metric.ball x₀ R := by
      have hz' :
          z ∈ (fun y : E => x₀ + R • y) ⁻¹' Metric.ball x₀ (R * (1 : ℝ)) := by
        rw [affine_preimage_ball_mul (d := d) (x₀ := x₀) (R := R) (ρ := (1 : ℝ)) hR]
        exact hz
      simpa using hz'
    exact hu_pos (x₀ + R • z) hz_ball
  have hsolR : IsSolution AR.1 uR := by
    change IsSolution
      (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSolution (d := d) (x₀ := x₀) (R := R) hR A.1 hsol
  have hbase := harnack (d := d) hd AR hu_posR hsolR
  change
    essSup (fun z : E => u (x₀ + R • z))
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) ≤
      Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf (fun z : E => u (x₀ + R • z))
          (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) at hbase
  rw [essSup_rescale_halfBall (d := d) (x₀ := x₀) (R := R) hR,
    essInf_rescale_halfBall (d := d) (x₀ := x₀) (R := R) hR] at hbase
  simpa [ballMeasure] using hbase
end DeGiorgi
