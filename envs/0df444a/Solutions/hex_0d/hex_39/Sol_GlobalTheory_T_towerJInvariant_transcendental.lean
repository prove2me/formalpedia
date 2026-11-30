-- Prove2me | solution 1 for GlobalTheory.T.towerJInvariant_transcendental
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:20:54.51358+00:00
-- url     : https://prove2.me/submissions/7597f5f7-ae2b-48e2-b0e1-e10aad7333b3

import Mathlib
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendental
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_00.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendentalStatement
import Theorems.hex_36.hex_0e.Thm_GlobalTheory_KZ_Tower_jK_transcendental


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε), Transcendental Ω X.jK := by
  first | exact @GlobalTheory.KZ.Tower.jK_transcendental | exact GlobalTheory.KZ.Tower.jK_transcendental | (intros; apply GlobalTheory.KZ.Tower.jK_transcendental <;> assumption)
end _root_.GlobalTheory.T
