-- Prove2me | solution 1 for HKOT23.FiniteSampler.unitary_representation_operators
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:30:12.820582+00:00
-- url     : https://prove2.me/submissions/785fa307-c386-480c-becc-bcf3e826f532

import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix ContinuousLinearMap InnerProductSpace

theorem solution {G I : Type*} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) :
    ∃ (T : G →* (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I))
      (U : G → EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I),
      Continuous T ∧
      (∀ g, T g = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (ρ g).val ∧ (U g).toContinuousLinearMap = T g) ∧
      ∀ g x y, inner ℂ (T g x) y = inner ℂ x (T g⁻¹ y) := by
  let f := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  let T : G →* (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
    { toFun := fun g => f (ρ g).val
      map_one' := by rw [ρ.map_one]; exact f.map_one
      map_mul' := by intro g h; rw [ρ.map_mul]; exact f.map_mul _ _ }
  have mU (g : G) : T g ∈ unitary (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) := by
    have H := (ρ g).property
    change f (ρ g).val ∈ unitary _
    constructor
    · rw [← map_star,← map_mul,H.1,map_one]
    · rw [← map_star,← map_mul,H.2,map_one]
  let U (g : G) : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I :=
    ⟨(T g).toLinearMap,ContinuousLinearMap.norm_map_of_mem_unitary (mU g)⟩
  have hc : Continuous (f : Matrix I I ℂ → (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)) :=
    f.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  refine ⟨T,U,hc.comp (continuous_subtype_val.comp hρ),fun _ => ⟨rfl,rfl⟩,?_⟩
  intro g x y
  have E : T g⁻¹ = star (T g) := by
    change f (ρ g⁻¹).val = star (f (ρ g).val)
    rw [map_inv,← map_star]
    rfl
  rw [E,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
