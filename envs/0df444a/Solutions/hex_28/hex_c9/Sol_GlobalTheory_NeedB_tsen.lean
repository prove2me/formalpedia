-- Prove2me | solution 1 for GlobalTheory.NeedB.tsen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:46:37.575235+00:00
-- url     : https://prove2.me/submissions/212b7d7b-9884-4c96-a16e-3ecdecf9c4bb

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_35.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FiniteExtensionLangStatement
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenLangRatFuncStatement
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenTheorem
import Theorems.hex_d4.hex_ea.Thm_GlobalTheory_T_exists_common_zero_homogeneous_ratFunc_of_mul_lt
import Theorems.hex_96.hex_1a.Thm_GlobalTheory_T_isFirstChernClass_of_finiteDimensional_of_forms_have_zeros


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.NeedB
namespace GlobalTheory.NeedB
theorem _root_.solution : Tsen := by
  intro k K _ _ _ _ _
  exact GlobalTheory.T.isFirstChernClass_of_finiteDimensional_of_forms_have_zeros (RatFunc k) K (GlobalTheory.T.exists_common_zero_homogeneous_ratFunc_of_mul_lt k)
end GlobalTheory.NeedB
