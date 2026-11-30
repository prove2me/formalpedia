-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBox.theta_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:20.863336+00:00
-- url     : https://prove2.me/submissions/ff2a5ade-9ffc-4af4-a907-b104048a8eda

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
import Theorems.hex_b4.hex_ec.Thm_GlobalTheory_CompanionTheory_ThetaBox_box_mem_schA
import Theorems.hex_91.hex_37.Thm_GlobalTheory_CompanionTheory_ThetaBox_thetaSum_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBox
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.ThetaBox
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ κ' : Type)
    [Fintype κ] [Fintype κ'], ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ',
    boxFun φ₁ φ₂ ∈ schA F (κ ⊕ κ') ∧ thetaSum F (boxFun φ₁ φ₂) = thetaSum F φ₁ * thetaSum F φ₂ := by
  intro F _ _ _ κ κ' _ _ φ₁ h₁ φ₂ h₂
  exact ⟨box_mem_schA F h₁ h₂, thetaSum_box F h₁ h₂⟩
end GlobalTheory.CompanionTheory.ThetaBox
