-- Prove2me | solution 1 for GlobalTheory.T.exists_kummerCharacterAtLevel_of_mem_kummerModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:00.960158+00:00
-- url     : https://prove2.me/submissions/f0f62f14-ed3e-4fd7-9eac-5569499f1544

import Mathlib
import Definitions.hex_17.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterAtLevelOfMemKummerModule
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterAtLevelOfMemKummerModuleStatement
import Theorems.hex_77.hex_c7.Thm_GlobalTheory_KZ_H3_exists_kum_of_mem_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], JHol X → ∀ (n : ℕ), ∀ x ∈ X.A l, ∃ χ : SL(2, ℤ) → ZMod (l ^ n), Kum X l n x χ := by
  first | exact @GlobalTheory.KZ.H3.exists_kum_of_mem_A | exact GlobalTheory.KZ.H3.exists_kum_of_mem_A | (intros; apply GlobalTheory.KZ.H3.exists_kum_of_mem_A <;> assumption)
end _root_.GlobalTheory.T
