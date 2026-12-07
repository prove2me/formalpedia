-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergRotation.a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:42.912878+00:00
-- url     : https://prove2.me/submissions/ddcf9266-b010-4321-acfe-8387f3bd7925

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Theorems.hex_bd.hex_79.Thm_GlobalTheory_CompanionTheory_RankinSelbergRotation_sF_mem
import Theorems.hex_4e.hex_e2.Thm_GlobalTheory_CompanionTheory_RankinSelbergRotation_whittakerGL2_smul_eq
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergRotation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinSelbergRotation
theorem _root_.solution : Ad3.R.A1 := by
  intro F _ _ _ _ _ _ ψ hψ μ₁ μ₂ φ h hφ
  exact ⟨GlobalTheory.CompanionTheory.WhittakerTrans.rt_mem hφ h, sF_mem hψ hφ, whittakerGL2_smul_eq ψ μ₁ μ₂ φ,
    fun g => GlobalTheory.CompanionTheory.WhittakerTrans.whittaker_right_translation_formula ψ μ₁ μ₂ φ g h⟩
end GlobalTheory.CompanionTheory.RankinSelbergRotation
