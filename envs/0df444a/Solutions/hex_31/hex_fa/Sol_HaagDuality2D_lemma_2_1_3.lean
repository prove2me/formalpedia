-- Prove2me | solution 1 for HaagDuality2D.lemma_2_1_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:15:17.354326+00:00
-- url     : https://prove2.me/submissions/84686ba2-e45a-47d9-a642-58c67fbf57d3

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

open HaagDuality2D
open scoped MatrixOrder

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω₀ : QLState ι) (π : QLRep ι ℋ) (Ω : ℋ) (Φ : Interaction ι)
    (hset : Setting212 ω₀ π Ω Φ) (Γ : Set Site) :
    projP π Φ Γ ∈ vN π Γ ∧ projP π Φ Γ Ω = Ω := by
  classical
  obtain ⟨_, ⟨hgns, _⟩, _, _, hpsd, hff⟩ := hset
  set K := kerSpace π Φ Γ with hK
  have memK : ∀ v, v ∈ K ↔
      ∀ X : {X : Finset Site // (X : Set Site) ⊆ Γ}, π.rep X.1 (Φ X.1) v = 0 := by
    intro v
    simp [K, kerSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  -- invariance of the closure of `K` under operators of the commutant
  have inv : ∀ T ∈ commutant π Γ, ∀ v ∈ K.topologicalClosure, T v ∈ K.topologicalClosure := by
    intro T hT
    have h1 : K ≤ K.topologicalClosure.comap (T : ℋ →ₗ[ℂ] ℋ) := by
      intro v hv
      simp only [Submodule.mem_comap]
      apply Submodule.le_topologicalClosure
      rw [memK] at hv ⊢
      intro X
      have hX : π.rep X.1 (Φ X.1) ∈ localImage π Γ := ⟨X.1, X.2, Φ X.1, rfl⟩
      have h' := congrArg (fun f => f v) (hT _ hX)
      simp only [ContinuousLinearMap.mul_apply] at h'
      rw [ContinuousLinearMap.coe_coe, h', hv X, map_zero]
    have h2 : K.topologicalClosure ≤ K.topologicalClosure.comap (T : ℋ →ₗ[ℂ] ℋ) := by
      apply Submodule.topologicalClosure_minimal _ h1
      exact K.isClosed_topologicalClosure.preimage T.continuous
    intro v hv
    exact h2 hv
  -- the commutant is closed under adjoints
  have starmem : ∀ T ∈ commutant π Γ, star T ∈ commutant π Γ := by
    intro T hT A hA
    obtain ⟨S, hS, X, rfl⟩ := hA
    have hA' : π.rep S (star X) ∈ localImage π Γ := ⟨S, hS, star X, rfl⟩
    have h := hT _ hA'
    rw [map_star] at h
    have h' := congrArg star h
    simp only [star_mul, star_star] at h'
    exact h'.symm
  constructor
  · intro T hT
    have hP := Submodule.isIdempotentElem_starProjection (K.topologicalClosure)
    have hc : Commute (K.topologicalClosure.starProjection) T := by
      rw [ContinuousLinearMap.IsIdempotentElem.commute_iff hP, Submodule.range_starProjection,
        Submodule.ker_starProjection]
      constructor
      · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
        intro x hx
        exact inv T hT x hx
      · apply ContinuousLinearMap.orthogonal_mem_invtSubmodule
        rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
        intro x hx
        have := inv (star T) (starmem T hT) x hx
        rwa [ContinuousLinearMap.star_eq_adjoint] at this
    exact hc.eq.symm
  · have hΩ : Ω ∈ K := by
      rw [memK]
      intro X
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hpsd X.1).nonneg
      have h0 : ⟪Ω, π.rep X.1 (Φ X.1) Ω⟫_ℂ = 0 := by
        rw [← hgns X.1 (Φ X.1)]; exact hff X.1
      rw [hB, map_mul, map_star] at h0 ⊢
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at h0
      rw [ContinuousLinearMap.mul_apply, h0, map_zero]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hΩ)
