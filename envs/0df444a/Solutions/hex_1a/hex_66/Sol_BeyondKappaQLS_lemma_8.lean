-- Prove2me | solution 1 for BeyondKappaQLS.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T00:46:47.782999+00:00
-- url     : https://prove2.me/submissions/4f08d4f7-c8b9-41f4-8e11-b0be86ec1cc5

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Order.ModularLattice

set_option autoImplicit false
open Submodule
local instance instCompleteFDComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.complete ℂ E

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (P₀ P₁ : E →L[ℂ] E)
    (h₀ : IsStarProjection P₀) (h₁ : IsStarProjection P₁) :
    let kerP₁P₀ : Submodule ℂ E := LinearMap.ker ((P₁ * P₀ : E →L[ℂ] E) : E →ₗ[ℂ] E)
    let imP₀P₁ : Submodule ℂ E := LinearMap.range ((P₀ * P₁ : E →L[ℂ] E) : E →ₗ[ℂ] E)
    let imP₀ : Submodule ℂ E := LinearMap.range (P₀ : E →ₗ[ℂ] E)
    let kerP₁ : Submodule ℂ E := LinearMap.ker (P₁ : E →ₗ[ℂ] E)
    (IsCompl kerP₁P₀ imP₀P₁ ∧ kerP₁P₀.IsOrtho imP₀P₁) ∧
    ((imP₀ ⊓ kerP₁) ⊔ (imP₀ ⊓ (imP₀ ⊓ kerP₁)ᗮ) = imP₀ ∧
      (imP₀ ⊓ kerP₁).IsOrtho (imP₀ ⊓ (imP₀ ⊓ kerP₁)ᗮ)) ∧
    imP₀ ⊓ kerP₁ ≤ kerP₁P₀ ∧ imP₀P₁ ≤ imP₀ ⊓ (imP₀ ⊓ kerP₁)ᗮ := by
  let K := LinearMap.ker ((P₁ * P₀ : E →L[ℂ] E) : E →ₗ[ℂ] E)
  let R := LinearMap.range ((P₀ * P₁ : E →L[ℂ] E) : E →ₗ[ℂ] E)
  let U := LinearMap.range (P₀ : E →ₗ[ℂ] E)
  let V := LinearMap.ker (P₁ : E →ₗ[ℂ] E)
  let S := U ⊓ V
  change (IsCompl K R ∧ K.IsOrtho R) ∧
    (S ⊔ (U ⊓ Sᗮ) = U ∧ S.IsOrtho (U ⊓ Sᗮ)) ∧ S ≤ K ∧ R ≤ U ⊓ Sᗮ
  have hR : Kᗮ = R := by
    dsimp [K, R]
    rw [LinearMap.orthogonal_ker]
    change ((P₁ : E →ₗ[ℂ] E) ∘ₗ (P₀ : E →ₗ[ℂ] E)).adjoint.range =
      ((P₀ : E →ₗ[ℂ] E) ∘ₗ (P₁ : E →ₗ[ℂ] E)).range
    rw [LinearMap.adjoint_comp, h₀.isSelfAdjoint.isSymmetric.adjoint_eq,
      h₁.isSelfAdjoint.isSymmetric.adjoint_eq]
  have hSU : S ≤ U := inf_le_left
  have hSK : S ≤ K := by
    rintro x ⟨hxU, hxV⟩
    rcases hxU with ⟨y, rfl⟩
    have hy : P₀ (P₀ y) = P₀ y :=
      congrArg (fun f : E →L[ℂ] E => f y) h₀.isIdempotentElem
    change P₁ (P₀ (P₀ y)) = 0
    rw [hy]
    exact hxV
  have hRU : R ≤ U := by
    rintro x ⟨y, rfl⟩
    exact ⟨P₁ y, rfl⟩
  refine ⟨?_, ⟨?_, (S.isOrtho_orthogonal_right).mono_right inf_le_right⟩,
    hSK, le_inf hRU (hR ▸ Submodule.orthogonal_le hSK)⟩
  · rw [← hR]
    exact ⟨K.isCompl_orthogonal, K.isOrtho_orthogonal_right⟩
  · rw [inf_comm U Sᗮ, ← sup_inf_assoc_of_le Sᗮ hSU,
      S.isCompl_orthogonal.sup_eq_top, top_inf_eq]
