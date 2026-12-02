-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_insertNth_smul_chartVec_158eb3c05f2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:41.324983+00:00
-- url     : https://prove2.me/submissions/3e060ce0-071d-4d8a-ab20-ee3ae4a9e2e9

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_19.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbChart
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
open scoped LinearAlgebra.Projectivization ENNReal
open MeasureTheory Set
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.FSInv
theorem _root_.solution (i : Fin (N + 1)) (t : ℂ) (z : Fin N → ℂ) :
    Fin.insertNth i t (t • z) = t • chartVec i z := by
  funext j
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · simp [chartVec]
  · simp [chartVec]
end GroundTheory.Heights₂.Heights.FSInv
