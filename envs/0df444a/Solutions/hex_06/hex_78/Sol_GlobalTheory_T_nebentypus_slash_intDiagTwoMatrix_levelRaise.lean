-- Prove2me | solution 1 for GlobalTheory.T.nebentypus_slash_intDiagTwoMatrix_levelRaise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:20.156605+00:00
-- url     : https://prove2.me/submissions/2b91459c-b805-4ad5-8b36-c4d31c49d550

import Mathlib
import Definitions.hex_df.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashIntDiagTwoMatrixLevelRaise
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_f0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashIntDiagTwoMatrixLevelRaiseStatement
import Theorems.hex_ea.hex_b9.Thm_GlobalTheory_HeckeFamilyMatrices_chiInv_slash_dg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) (B : ℍ → ℂ), 0 < l → ChiInv k N N χ B → ChiInv k N (N * l) χ (B ∣[k] toGL (dg l 1)) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.chiInv_slash_dg | exact GlobalTheory.HeckeFamilyMatrices.chiInv_slash_dg | (intros; apply GlobalTheory.HeckeFamilyMatrices.chiInv_slash_dg <;> assumption)
end _root_.GlobalTheory.T
