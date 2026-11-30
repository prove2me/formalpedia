-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_chernCoeff_one_ac8a87a7674d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:44:18.271156+00:00
-- url     : https://prove2.me/submissions/28e0c0df-cef0-4344-aafb-cd9b49db22da

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_19.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (z : Fin 1 → ℂ) :
    chernCoeff (N := 1) 0 z 0 0 = ((1 / (2 * Real.pi * (1 + ‖z 0‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  rw [chernCoeff_apply]
  simp only [normSqSum, Fin.sum_univ_one, Matrix.one_apply_eq, Complex.conj_mul']
  have hS : 0 < 1 + ‖z 0‖ ^ 2 := by positivity
  have hS' : (1 + (‖z 0‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hS.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring
end GroundTheory.Heights₂.Heights.CP
