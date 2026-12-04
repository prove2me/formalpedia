-- Prove2me | Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
-- name    : GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:17.043+00:00
-- url     : https://prove2.me/theorems/54878fc0-ce68-5431-9a22-f3736307de8b
-- title:
--   Partial Fourier Adelic Pi
-- statement:
--   Definitions and structural lemmas for Partial Fourier Adelic Pi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  Module
open scoped NumberField.AdeleRing SchwartzMap FourierTransform Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
variable (K ι κ) in

def toEuclidSplit : ((ι ⊕ κ) → mixedSpace K) ≃L[ℝ] (ι → mixedSpace K) × EuclidPi K κ :=
  (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ (mixedSpace K)).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ (ι → mixedSpace K)).prodCongr (toEuclidPi K))
variable (K ι κ) in

def toEuclidSplitConj : ((ι ⊕ κ) → mixedSpace K) ≃L[ℝ] (ι → mixedSpace K) × EuclidPi K κ :=
  (LinearEquiv.sumArrowLequivProdArrow ι κ ℝ (mixedSpace K)).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ (ι → mixedSpace K)).prodCongr (toEuclidPiConj K))
def mixedPartialFourier (φ : ((ι ⊕ κ) → mixedSpace K) → ℂ) (x : (ι ⊕ κ) → mixedSpace K) : ℂ :=
  mixedFourierPi K (fun u : κ → mixedSpace K ↦ φ (Sum.elim (fun i ↦ x (.inl i)) u))
    (fun k ↦ x (.inr k))
def mixedPartialFourierSchwartz (φ : 𝓢((ι ⊕ κ) → mixedSpace K, ℂ)) :
    𝓢((ι ⊕ κ) → mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidSplitConj K ι κ)
    (partialFourierSndSchwartz
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidSplit K ι κ).symm φ))
def finitePartialFourier (g : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ) (x : (ι ⊕ κ) → 𝔸ᶠ[K]) : ℂ :=
  finiteFourierPi K (fun t : κ → 𝔸ᶠ[K] ↦ g (Sum.elim (fun i ↦ x (.inl i)) t)) (fun k ↦ x (.inr k))
def partialFourierPi (F : ((ι ⊕ κ) → 𝔸[K]) → ℂ) (z : (ι ⊕ κ) → 𝔸[K]) : ℂ :=
  adelicFourierPi K (fun y : κ → 𝔸[K] ↦ F (Sum.elim (fun i ↦ z (.inl i)) y)) (fun k ↦ z (.inr k))
end
end GroundTheory.Heights₂.Theta


