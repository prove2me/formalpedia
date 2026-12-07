-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConjAtPlaces.conjPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:27.931562+00:00
-- url     : https://prove2.me/submissions/c8040e97-96d1-48f9-b7be-06517de76e0e

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
import Theorems.hex_62.hex_4e.Thm_GlobalTheory_CompanionTheory_ConjAtPlaces_norm_conjCompl
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConjAtPlaces
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable {E}
namespace GlobalTheory.CompanionTheory.ConjAtPlaces
theorem _root_.solution : ConjPlaces := by
  intro E _ _ _
  refine ⟨fun v u => ?_, fun c => conjAd_algebraMap c, conjPerm E, conjCompl, norm_conjCompl, fun w u => ?_⟩
  · exact congrFun (GlobalTheory.ThetaPull.pInf_conjAd u) v
  · rfl
end GlobalTheory.CompanionTheory.ConjAtPlaces
