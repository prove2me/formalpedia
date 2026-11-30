-- Prove2me | solution 1 for GlobalTheory.T.admissible_dictionary_of_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:20:26.886133+00:00
-- url     : https://prove2.me/submissions/8b4f0972-5e2a-4215-b128-5c0205f6e852

import Mathlib
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleDictionaryOfParams
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_d3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleDictionaryOfParamsStatement
import Theorems.hex_c9.hex_79.Thm_GlobalTheory_AlgCharFromGal_main
import Theorems.hex_0e.hex_85.Thm_GlobalTheory_BridgeAdmDict_main
import Theorems.hex_ce.hex_40.Thm_GlobalTheory_JumpDictRec_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TwSys.Cheb → ∀ D : D7, SumRepresentations.adm2 D → WeightParam D → BlockCharParam D → AdmissibleParameterJ.AdmDict D := by
  first | exact @GlobalTheory.BridgeAdmDict.main | exact GlobalTheory.BridgeAdmDict.main | (intros; apply GlobalTheory.BridgeAdmDict.main <;> assumption)
end _root_.GlobalTheory.T
