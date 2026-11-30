-- Prove2me | solution 1 for GlobalTheory.FockAlg.HarmStable.fockHarmonicsSecondMember_kStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:45.55457+00:00
-- url     : https://prove2.me/submissions/a275494b-1a8f-4764-aacf-45ca5381cdc0

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Theorems.hex_d9.hex_0b.Thm_GlobalTheory_FockAlg_HarmStable_map_mem_lowKer
import Theorems.hex_a8.hex_85.Thm_GlobalTheory_FockAlg_HarmStable_degZero_fockAct1
import Theorems.hex_fb.hex_e7.Thm_GlobalTheory_FockAlg_HarmStable_degZero_fockAct2
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FockAlg_HarmStable_isPC_bracket
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable
variable {p q r s : ℕ}
namespace GlobalTheory.FockAlg.HarmStable
theorem _root_.solution : KStable (fockAct1 p q r s) (sub2 p q r s) ∧
    KStable (fockAct2 p q r s) (sub2 p q r s) := by
  obtain ⟨-, h1, -, h3⟩ := GlobalTheory.T.fockOperators_lie_representation_commute p q r s
  exact ⟨fun Y hY _ hw => map_mem_lowKer (degZero_fockAct1 hY)
      (fun Z hZ => Or.inr ⟨_, isPC_bracket hY hZ, h1 Z Y⟩) hw,
    fun Y hY _ hw => map_mem_lowKer (degZero_fockAct2 hY)
      (fun Z _ => Or.inl (h3 Z Y)) hw⟩
end GlobalTheory.FockAlg.HarmStable
