-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.QSplitPf.qSplitOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:16.271687+00:00
-- url     : https://prove2.me/submissions/2d28a97b-1aee-4fd3-babc-d144f4790ca8

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_fb.hex_10.Thm_GlobalTheory_CompanionTheory_QSplitPf_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
namespace GlobalTheory.CompanionTheory.QSplitPf
theorem _root_.solution : QSplitOf :=
  fun hQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ α _ β _ _ e he hmap Γ _ Γ' K U hΓ hinj hKo hKc hUo F₁ F₂ hF₁ _ hl₁ hl₂ hr₂
    hS hfin => core hQ μ α β e he hmap Γ Γ' K U hΓ hinj hKo hKc hUo F₁ F₂ hF₁ hl₁ hl₂ hr₂ hS hfin
end GlobalTheory.CompanionTheory.QSplitPf
