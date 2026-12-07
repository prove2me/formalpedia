-- Prove2me | solution 1 for GlobalTheory.T.algebraicCharacter_of_adm2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:30.974779+00:00
-- url     : https://prove2.me/submissions/6ab63264-3304-448b-aab9-e1821a911380

import Definitions.hex_fa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicCharacterOfAdmStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_f5.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltAltBis
import Definitions.hex_15.hex_e5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AlgebraicCharacterOfAdm
import Theorems.hex_69.hex_94.Thm_GlobalTheory_AlgCharFromGal_main_alt_alt_alt
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, _root_.Formalism.MainNotions.SumRepresentations.adm2_alt D → GlobalTheory.JumpDictionaryFoundation.AlgebraicCharacter_at D := by
  first | exact @_root_.GlobalTheory.AlgCharFromGal.main_alt_alt_alt | exact _root_.GlobalTheory.AlgCharFromGal.main_alt_alt_alt | (intros; apply _root_.GlobalTheory.AlgCharFromGal.main_alt_alt_alt <;> assumption)
end _root_.GlobalTheory.T
