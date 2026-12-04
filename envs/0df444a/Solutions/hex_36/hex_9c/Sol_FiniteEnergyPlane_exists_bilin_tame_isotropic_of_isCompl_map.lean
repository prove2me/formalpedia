-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bilin_tame_isotropic_of_isCompl_map
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T11:53:47.137491+00:00
-- url     : https://prove2.me/submissions/6a86baaf-46cf-4666-b845-7d2f2f0b816a

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.EuclideanDist



namespace FiniteEnergyPlane

theorem exists_bilin_tame_isotropic_of_isCompl_map_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ σ : E →L[ℝ] E →L[ℝ] ℝ, (∀ ξ η, σ ξ η = -σ η ξ) ∧ (∀ ξ ∈ L, ∀ η ∈ L, σ ξ η = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ξ, ‖ξ‖ ^ 2 ≤ c * σ ξ (J₀ ξ) := by
  have hJJ : ∀ ξ, J₀ (J₀ ξ) = -ξ := fun ξ => by
    simpa using congrArg (fun T : E →L[ℝ] E => T ξ) hJ₀
  set Q : Submodule ℝ E := L.map (J₀ : E →ₗ[ℝ] E) with hQ
  -- the projection onto `L` along `J₀ L`
  set πl : E →ₗ[ℝ] E := L.projection Q hL with hπl
  set π : E →L[ℝ] E := LinearMap.toContinuousLinearMap πl with hπ
  have hπapp : ∀ ξ, π ξ = L.projection Q hL ξ := fun ξ => rfl
  have hπL : ∀ ξ ∈ L, π ξ = ξ := fun ξ hξ => by
    rw [hπapp, Submodule.projection_apply_of_mem_left hL hξ]
  have hπQ : ∀ ξ ∈ Q, π ξ = 0 := fun ξ hξ => by
    rw [hπapp, Submodule.projection_apply_of_mem_right hL hξ]
  have hπmem : ∀ ξ, π ξ ∈ L := fun ξ => by rw [hπapp]; exact Submodule.projection_apply_mem hL ξ
  have hJL : ∀ ξ ∈ L, J₀ ξ ∈ Q := fun ξ hξ => ⟨ξ, hξ, rfl⟩
  -- every vector is recovered from its two projections
  have hdecomp : ∀ ξ, ξ = π ξ - J₀ (π (J₀ ξ)) := by
    intro ξ
    have hwQ : ξ - π ξ ∈ Q := by rw [hπapp]; exact Submodule.sub_projection_mem hL ξ
    obtain ⟨l, hlL, hl⟩ := hwQ
    have hξ : ξ = π ξ + J₀ l := by
      have : J₀ l = ξ - π ξ := hl
      rw [this]; abel
    have hπJ : π (J₀ ξ) = -l := by
      conv_lhs => rw [hξ]
      rw [map_add, hJJ, map_add, map_neg, hπQ _ (hJL _ (hπmem ξ)), hπL l hlL, zero_add]
    rw [hπJ, map_neg, sub_neg_eq_add]; exact hξ
  -- an inner product on the target
  set n := Module.finrank ℝ E
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := toEuclidean
  let TL : E →L[ℝ] EuclideanSpace ℝ (Fin n) := T.toContinuousLinearMap
  let TS : EuclideanSpace ℝ (Fin n) →L[ℝ] E := T.symm.toContinuousLinearMap
  set m : ℝ := ‖TS‖ + 1 with hmdef
  have hm : 0 < m := by positivity
  have hTlow : ∀ ξ : E, ‖ξ‖ ≤ m * ‖TL ξ‖ := by
    intro ξ
    have h1 : TS (TL ξ) = ξ := T.symm_apply_apply ξ
    have h2 := TS.le_opNorm (TL ξ)
    rw [h1] at h2
    nlinarith [norm_nonneg (TL ξ)]
  set M : E →L[ℝ] EuclideanSpace ℝ (Fin n) := TL.comp π with hM
  let gB : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp M M + (innerSL ℝ).bilinearComp (M.comp J₀) (M.comp J₀)
  have hg : ∀ ξ η, gB ξ η = inner ℝ (M ξ) (M η) + inner ℝ (M (J₀ ξ)) (M (J₀ η)) :=
    fun ξ η => rfl
  refine ⟨gB.comp J₀, ?_, ?_, ?_⟩
  · intro ξ η
    show gB (J₀ ξ) η = -gB (J₀ η) ξ
    rw [hg, hg, hJJ, hJJ, map_neg, map_neg, inner_neg_left, inner_neg_left,
      real_inner_comm (M (J₀ η)) (M ξ), real_inner_comm (M η) (M (J₀ ξ))]
    ring
  · intro ξ hξ η hη
    show gB (J₀ ξ) η = 0
    have h1 : M (J₀ ξ) = 0 := by simp [hM, hπQ _ (hJL ξ hξ)]
    have h2 : M (J₀ η) = 0 := by simp [hM, hπQ _ (hJL η hη)]
    rw [hg, hJJ, h1, map_neg, inner_zero_left, inner_neg_left, h2, inner_zero_right]
    simp
  · set k : ℝ := m * (1 + ‖J₀‖) with hk
    refine ⟨2 * k ^ 2 + 1, by positivity, fun ξ => ?_⟩
    have hval : (gB.comp J₀) ξ (J₀ ξ) = ‖M (J₀ ξ)‖ ^ 2 + ‖M ξ‖ ^ 2 := by
      show gB (J₀ ξ) (J₀ ξ) = _
      rw [hg, hJJ, map_neg, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [hval]
    have hb : ‖ξ‖ ≤ k * (‖M ξ‖ + ‖M (J₀ ξ)‖) := by
      have e := hdecomp ξ
      have h1 : ‖π ξ‖ ≤ m * ‖M ξ‖ := hTlow (π ξ)
      have h2 : ‖π (J₀ ξ)‖ ≤ m * ‖M (J₀ ξ)‖ := hTlow (π (J₀ ξ))
      have h3 : ‖J₀ (π (J₀ ξ))‖ ≤ ‖J₀‖ * ‖π (J₀ ξ)‖ := J₀.le_opNorm _
      have hJn := norm_nonneg J₀
      calc ‖ξ‖ = ‖π ξ - J₀ (π (J₀ ξ))‖ := by rw [← e]
        _ ≤ ‖π ξ‖ + ‖J₀ (π (J₀ ξ))‖ := norm_sub_le _ _
        _ ≤ m * ‖M ξ‖ + ‖J₀‖ * (m * ‖M (J₀ ξ)‖) := by
            gcongr; exact h3.trans (mul_le_mul_of_nonneg_left h2 hJn)
        _ ≤ k * (‖M ξ‖ + ‖M (J₀ ξ)‖) := by
            rw [hk]
            have := norm_nonneg (M ξ); have := norm_nonneg (M (J₀ ξ))
            have : 0 ≤ m * ‖J₀‖ * ‖M ξ‖ := by positivity
            have : 0 ≤ m * ‖M (J₀ ξ)‖ := by positivity
            nlinarith
    have hk0 : 0 ≤ k := by positivity
    have hsq : ‖ξ‖ ^ 2 ≤ (k * (‖M ξ‖ + ‖M (J₀ ξ)‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [sq_nonneg (‖M ξ‖ - ‖M (J₀ ξ)‖), norm_nonneg (M ξ), norm_nonneg (M (J₀ ξ)),
      sq_nonneg (‖M ξ‖ + ‖M (J₀ ξ)‖)]

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ σ : E →L[ℝ] E →L[ℝ] ℝ, (∀ ξ η, σ ξ η = -σ η ξ) ∧ (∀ ξ ∈ L, ∀ η ∈ L, σ ξ η = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ξ, ‖ξ‖ ^ 2 ≤ c * σ ξ (J₀ ξ) :=
  exists_bilin_tame_isotropic_of_isCompl_map_aux J₀ hJ₀ L hL
