-- Prove2me | Definitions.hex_f1.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPrimitiveFormFullBranchConstant
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPrimitiveFormFullBranchConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T05:25:49.674284+00:00
-- url     : https://prove2.me/theorems/f1f27426-0f8f-4417-aa0d-8d59d01b007a
-- title:
--   St Primitive Form Full Branch Constant
-- statement:
--   Definitions and structural lemmas for St Primitive Form Full Branch Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StPrimitiveFormFullBranchConstant.lean

import Mathlib
import Definitions.hex_a5.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPrimitiveFormSheetedIffRootFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
def PrimitiveFormFullBranchConstant.Statement : Prop :=
  ∀ (σ : Type) [Fintype σ] (X W N' : Set (σ → ℂ)) (k : ℕ) (f : Fin k → (σ → ℂ) → ℂ) (d : ℕ)
    (A : (σ → ℂ) →L[ℂ] (Fin d → ℂ)) (ℓ : (σ → ℂ) →L[ℂ] ℂ) (N : ℕ) (a : Fin N → (Fin d → ℂ) → ℂ)
    (δ : (Fin d → ℂ) → ℂ) (q : σ → Fin N → (Fin d → ℂ) → ℂ) (B O : Set (Fin d → ℂ)) (r : (Fin d → ℂ) → ℂ),
    IsOpen W → IsOpen N' → closure W ⊆ N' → (∀ i, AnalyticOnNhd ℂ (f i) N') →
    X ∩ N' = {z | z ∈ N' ∧ ∀ i, f i z = 0} →
    (∀ z ∈ X ∩ closure W, A z ∈ B → z ∈ W) →
    (∀ z ∈ X ∩ W, ℓ z ^ N + ∑ j, a j (A z) * ℓ z ^ (j : ℕ) = 0) →
    IsOpen B → (∀ j, AnalyticOnNhd ℂ (a j) B) → AnalyticOnNhd ℂ δ B → (∀ i j, AnalyticOnNhd ℂ (q i j) B) →
    IsOpen O → IsPreconnected O → O ⊆ B → (∀ s ∈ O, δ s ≠ 0) →
    (∀ s ∈ O, (Polynomial.X ^ N + ∑ j, Polynomial.C (a j s) * Polynomial.X ^ (j : ℕ) : Polynomial ℂ).Separable) →
    AnalyticOnNhd ℂ r O → (∀ s ∈ O, r s ^ N + ∑ j, a j s * r s ^ (j : ℕ) = 0) →
    ∀ s ∈ O, ∀ s' ∈ O,
      (PrimitiveFormRootFull X W A ℓ δ q s (r s) ↔ PrimitiveFormRootFull X W A ℓ δ q s' (r s'))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


