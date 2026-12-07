-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerTrans.sTrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:36.744368+00:00
-- url     : https://prove2.me/submissions/a3c9aa94-54f3-4f41-ad49-80f09c9bb5a0

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Theorems.hex_89.hex_fb.Thm_GlobalTheory_CompanionTheory_WhittakerTrans_rt_mem
import Theorems.hex_78.hex_82.Thm_GlobalTheory_CompanionTheory_WhittakerTrans_whittaker_right_translation_formula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTrans
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WhittakerTrans
theorem _root_.solution : Ad3.SchwartzSpaceL2.STrans := by
  intro F _ _ _ _ _ _ ψ _ μ₁ μ₂ _ _ φ hφ h
  exact ⟨rt_mem hφ h, fun g => whittaker_right_translation_formula ψ μ₁ μ₂ φ g h⟩
end GlobalTheory.CompanionTheory.WhittakerTrans
