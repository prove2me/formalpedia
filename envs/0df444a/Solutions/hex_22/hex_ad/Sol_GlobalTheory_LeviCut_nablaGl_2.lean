-- Prove2me | solution 2 for GlobalTheory.LeviCut.nablaGl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:13.360484+00:00
-- url     : https://prove2.me/submissions/102982ca-8a6f-4a0f-b223-20596a715d48

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleStructureGlProof
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_LeviCut_NablaStr_glRel_eV
import Theorems.hex_26.hex_40.Thm_GlobalTheory_LeviCut_NablaStr_wtSpan_eV
import Theorems.hex_1a.hex_e8.Thm_GlobalTheory_LeviCut_NablaStr_dom_eV
import Theorems.hex_86.hex_f6.Thm_GlobalTheory_LeviCut_NablaStr_divStable_eV
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable
import Theorems.hex_97.hex_e7.Thm_Formalism_GradedWeylDivisibility_weylRowDivStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
open NablaStr
namespace GlobalTheory.LeviCut
theorem _root_.solution : NablaGl := by
  intro N ν _
  refine ⟨glRel_eV N ν, wtSpan_eV N ν, dom_eV N ν, divStable_eV N ν _ ?_, divStable_eV N ν _ ?_⟩
  · intro a b k f hf
    exact rowDivStable ℤ N N ν a b k f hf
  · intro a b k f hf
    exact weylRowDivStable ℤ N N le_rfl ν a b k f hf
end GlobalTheory.LeviCut
