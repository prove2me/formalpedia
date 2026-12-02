-- Prove2me | solution 1 for P2M_DeGiorgi_crossoverC__pos_c97431b9ff04
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:31.936971+00:00
-- url     : https://prove2.me/submissions/015703f2-8612-4e58-a0bb-3c68dc70d3f6

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_7d.hex_e9.Thm_DeGiorgi_crossover_bmo_scale_nonneg
import Theorems.hex_d6.hex_26.Thm_DeGiorgi_C_JN_pos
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
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution : 0 < c_crossover' d := by
  unfold c_crossover'
  have hbmo_nonneg : 0 ≤ c_crossover_bmo_scale d := crossover_bmo_scale_nonneg (d := d)
  have hCJN_nonneg : 0 ≤ C_JN d := (C_JN_pos d).le
  have hX_nonneg : 0 ≤ C_JN d * c_crossover_bmo_scale d := by
    exact mul_nonneg hCJN_nonneg hbmo_nonneg
  have hden_pos : 0 < 2 * C_JN d * c_crossover_bmo_scale d + 1 := by
    nlinarith
  simpa [one_div] using (inv_pos.mpr hden_pos)
end DeGiorgi
