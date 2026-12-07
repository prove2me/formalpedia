-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.sliceForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:34.937584+00:00
-- url     : https://prove2.me/submissions/e4ec66c3-cab3-4c5a-8592-9e196c24896c

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
import Theorems.hex_99.hex_cb.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_fubini3
import Theorems.hex_02.hex_84.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_integrable_J
import Theorems.hex_ad.hex_2b.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_mul_Lpart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ →
    ∀ p : Matrix (Fin 2) (Fin 2) F → ℂ, SB2 p →
      ∫ u, (ψ u : ℂ) * Lpart ψ (fun M => p ((uni2 (-u)).val * M)) ∂selfDualMeasure ψ = rr ψ p 1 := by
  intro F _ _ _ _ _ _ ψ hψ p hp
  have h1 : ∫ u, (ψ u : ℂ) * Lpart ψ (fun M => p ((uni2 (-u)).val * M)) ∂selfDualMeasure ψ =
      ∫ u, (fun b => ∫ d, ∫ a, J ψ p (a, b, d) ∂selfDualMeasure ψ ∂selfDualMeasure ψ) (-u) ∂selfDualMeasure ψ :=
    integral_congr_ae (Filter.Eventually.of_forall fun u => mul_Lpart hψ.1 hp u)
  have h2 := integral_neg_eq_self (fun b => ∫ d, ∫ a, J ψ p (a, b, d) ∂selfDualMeasure ψ ∂selfDualMeasure ψ)
    (selfDualMeasure ψ)
  rw [h1, h2, fubini3 _ _ (integrable_J hψ.1 hp)]
  rfl
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
