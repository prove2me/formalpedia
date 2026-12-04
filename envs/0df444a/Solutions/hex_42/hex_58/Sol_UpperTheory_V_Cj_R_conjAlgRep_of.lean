-- Prove2me | solution 1 for UpperTheory.V.Cj.R.conjAlgRep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:13:37.250129+00:00
-- url     : https://prove2.me/submissions/2db0a133-1415-4477-965f-c7a17562425f

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.R
namespace UpperTheory.V.Cj.R
theorem _root_.solution (h : ConjAlgMat) : ConjAlgRep := by
  intro E _ _ _ a Ξ σ
  obtain ⟨M, hr, hi, h1, h2⟩ := h E a Ξ σ
  exact ⟨⟨Ξ.d, M, hr, Ξ.pos, hi⟩, ⟨rfl, fun γ i j => congrFun (congrFun (h1 γ) i) j⟩, h2⟩
end UpperTheory.V.Cj.R
