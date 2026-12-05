-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QSplitPf.qSplitOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:23.518498+00:00
-- url     : https://prove2.me/submissions/d57d1076-875c-46af-a48c-8ce9d42e7103

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_fb.hex_10.Thm_GlobalTheory_CompanionTheory_QSplitPf_core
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
theorem solution : QSplitOf := by
  exact fun hQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ α _ β _ _ e he hmap Γ _ Γ' K U hΓ hinj hKo hKc hUo F₁ F₂ hF₁ _ hl₁ hl₂ hr₂
    hS hfin => core hQ μ α β e he hmap Γ Γ' K U hΓ hinj hKo hKc hUo F₁ F₂ hF₁ hl₁ hl₂ hr₂ hS hfin
