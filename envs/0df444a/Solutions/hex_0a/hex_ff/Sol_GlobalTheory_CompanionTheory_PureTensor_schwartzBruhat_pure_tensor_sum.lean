-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PureTensor.schwartzBruhat_pure_tensor_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:22.090249+00:00
-- url     : https://prove2.me/submissions/482e96bf-4b0a-4056-a081-b0e73f8e728e

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Theorems.hex_86.hex_fe.Thm_GlobalTheory_CompanionTheory_PureTensor_exists_pure_sum
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.PureTensor
theorem _root_.solution (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h : IsLocallyConstant Φ)
    (hc : HasCompactSupport Φ) :
    ∃ (n : ℕ) (f : Fin n → Matrix (Fin 2) (Fin 2) F → ℂ) (g : Fin n → (Fin 2 → F) → ℂ),
      (∀ i, SB2 (f i)) ∧ (∀ i, IsLocallyConstant (g i) ∧ HasCompactSupport (g i)) ∧
      ∀ A y, Φ (cat3 A y) = ∑ i, f i A * g i y := by
  obtain ⟨n, f, g, hf, hg, hfg⟩ := exists_pure_sum (Φ := Φ ∘ cat3Homeo)
    (h.comp_continuous cat3Homeo.continuous) (hc.comp_homeomorph cat3Homeo)
  exact ⟨n, f, g, hf, hg, fun A y => hfg A y⟩
end GlobalTheory.CompanionTheory.PureTensor
