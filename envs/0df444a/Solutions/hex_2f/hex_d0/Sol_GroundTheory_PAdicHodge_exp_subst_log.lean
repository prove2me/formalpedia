-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exp_subst_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:39.26155+00:00
-- url     : https://prove2.me/submissions/a90b74e9-f6a5-4972-ba2b-5b0a02d999dc

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Theorems.hex_dc.hex_06.Thm_GroundTheory_PAdicHodge_one_add_X_mul_geom
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open PowerSeries
namespace GroundTheory.PAdicHodge
theorem _root_.solution : (exp ℚ).subst (log ℚ) = (1 + X : ℚ⟦X⟧) := by
  have hS : HasSubst (log ℚ) := HasSubst.log
  set F : ℚ⟦X⟧ := (exp ℚ).subst (log ℚ) with hF
  set G : ℚ⟦X⟧ := mk (fun n => algebraMap ℚ ℚ ((-1) ^ n)) with hG
  have h1 : (1 + X : ℚ⟦X⟧) * G = 1 := one_add_X_mul_geom
  have hF' : d⁄dX ℚ F = F * G := by
    rw [hF, derivative_subst hS, derivative_exp, deriv_log]
  have hG' : d⁄dX ℚ G = -(G * G) := by
    have h := congrArg (d⁄dX ℚ) h1
    rw [Derivation.leibniz, derivative_one, map_add, derivative_one, derivative_X, zero_add,
      smul_eq_mul, smul_eq_mul, mul_one] at h
    calc d⁄dX ℚ G = G * ((1 + X) * d⁄dX ℚ G) := by
          rw [← mul_assoc, mul_comm G, h1, one_mul]
      _ = -(G * G) := by
          rw [show (1 + X) * d⁄dX ℚ G = -G from eq_neg_of_add_eq_zero_left h]
          ring
  have hc : constantCoeff F = 1 := by
    have h0 : MvPowerSeries.constantCoeff (log ℚ) = 0 := constantCoeff_log
    have hz := constantCoeff_subst_eq_zero h0 (exp ℚ - 1) (by simp [constantCoeff_exp])
    have hsub : (exp ℚ - 1 : ℚ⟦X⟧).subst (log ℚ) = F - 1 := by
      rw [hF, ← coe_substAlgHom hS, map_sub, map_one]
    rw [hsub, map_sub, map_one, sub_eq_zero] at hz
    exact hz
  have hGc : constantCoeff G = 1 := by
    rw [hG, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  have hH : F * G = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, hF', hG', derivative_one, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, hc, hGc, map_one, mul_one]
  calc F = F * ((1 + X) * G) := by rw [h1, mul_one]
    _ = (F * G) * (1 + X) := by ring
    _ = 1 + X := by rw [hH, one_mul]
end GroundTheory.PAdicHodge
