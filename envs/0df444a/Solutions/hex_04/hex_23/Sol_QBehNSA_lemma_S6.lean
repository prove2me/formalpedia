-- Prove2me | solution 1 for QBehNSA.lemma_S6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:45:20.611289+00:00
-- url     : https://prove2.me/submissions/766b1378-614d-43d0-8033-36d6af2997e0

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve

open QBehNSA
open scoped InnerProductSpace

set_option linter.deprecated false
private lemma s6_core {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : H) (A B : Fin 4 → H →L[ℂ] H) (hψ : ‖ψ‖ = 1)
    (hA : ∀ i, IsStarProjection (A i))
    (hcomm : ∀ i j, A i * B j = B j * A i)
    (hAB : ∀ i, A i ψ = B i ψ) (α : ℝ) (hS : (∑ i, A i) ψ = (α : ℂ) • ψ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      Nontrivial K ∧ ∃ P : Fin 4 → K →L[ℂ] K,
        (∀ i, IsStarProjection (P i)) ∧ ∑ i, P i = (α : ℂ) • (1 : K →L[ℂ] K) := by
  set 𝔅 : Subalgebra ℂ (H →L[ℂ] H) := Algebra.adjoin ℂ (Set.range B) with h𝔅
  have hA𝔅 : ∀ i, ∀ X ∈ 𝔅, A i * X = X * A i := by
    intro i X hX
    have hle : 𝔅 ≤ Subalgebra.centralizer ℂ ({A i} : Set (H →L[ℂ] H)) := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hcomm i j
    have := hle hX
    rw [Subalgebra.mem_centralizer_iff] at this
    exact this (A i) rfl
  set S := ∑ i, A i with hSdef
  have hS𝔅 : ∀ X ∈ 𝔅, S * X = X * S := by
    intro X hX
    rw [hSdef, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hA𝔅 i X hX)
  set K₀ : Submodule ℂ H := (Subalgebra.toSubmodule 𝔅).map
    ((ContinuousLinearMap.apply ℂ H ψ : (H →L[ℂ] H) →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] H) with hK₀
  have hmemK₀ : ∀ y, y ∈ K₀ ↔ ∃ X ∈ 𝔅, X ψ = y := by
    intro y
    rw [hK₀, Submodule.mem_map]
    rfl
  set K := K₀.topologicalClosure with hK
  have hKclosed : IsClosed (K : Set H) := K₀.isClosed_topologicalClosure
  have hAK₀ : ∀ i, ∀ y ∈ K₀, A i y ∈ K₀ := by
    intro i y hy
    obtain ⟨X, hX, rfl⟩ := (hmemK₀ y).mp hy
    refine (hmemK₀ _).mpr ⟨X * B i, 𝔅.mul_mem hX (Algebra.subset_adjoin ⟨i, rfl⟩), ?_⟩
    rw [ContinuousLinearMap.mul_apply, ← hAB i, ← ContinuousLinearMap.mul_apply,
      ← hA𝔅 i X hX, ContinuousLinearMap.mul_apply]
  have hAK : ∀ i, ∀ y ∈ K, A i y ∈ K := by
    intro i
    have hle : K ≤ K.comap (A i : H →ₗ[ℂ] H) := by
      apply Submodule.topologicalClosure_minimal
      · intro y hy
        exact K₀.le_topologicalClosure (hAK₀ i y hy)
      · exact hKclosed.preimage (A i).continuous
    intro y hy
    exact hle hy
  have hSK : ∀ y ∈ K, S y = (α : ℂ) • y := by
    have hle : K ≤ LinearMap.ker ((S - (α : ℂ) • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      apply Submodule.topologicalClosure_minimal
      · intro y hy
        obtain ⟨X, hX, rfl⟩ := (hmemK₀ y).mp hy
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, sub_eq_zero,
          ← ContinuousLinearMap.mul_apply, hS𝔅 X hX, ContinuousLinearMap.mul_apply, hS,
          map_smul]
      · exact (S - (α : ℂ) • (1 : H →L[ℂ] H)).isClosed_ker
    intro y hy
    have := hle hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at this
    exact this
  have hψK : ψ ∈ K := K₀.le_topologicalClosure ((hmemK₀ ψ).mpr ⟨1, 𝔅.one_mem, rfl⟩)
  have : IsClosed (K : Set H) := hKclosed
  have hcK : CompleteSpace K := hKclosed.completeSpace_coe
  refine ⟨K, inferInstance, inferInstance, hcK, ?_, fun i =>
    ((A i).comp K.subtypeL).codRestrict K (fun x => hAK i x x.2), fun i => ?_, ?_⟩
  · refine ⟨⟨⟨ψ, hψK⟩, 0, fun h => ?_⟩⟩
    have : ψ = 0 := congrArg Subtype.val h
    rw [this, norm_zero] at hψ
    exact zero_ne_one hψ
  · refine ⟨?_, ?_⟩
    · show _ * _ = _
      ext x
      change (A i) ((A i) (x : H)) = (A i) (x : H)
      rw [← ContinuousLinearMap.mul_apply, (hA i).isIdempotentElem.eq]
    · apply LinearMap.IsSymmetric.isSelfAdjoint
      intro x y
      simp only [ContinuousLinearMap.coe_coe, Submodule.coe_inner,
        ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply]
      exact (hA i).isSelfAdjoint.isSymmetric x y
  · ext x
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, Submodule.coe_sum,
      ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      Submodule.coe_smul]
    have := hSK x x.2
    rw [hSdef, ContinuousLinearMap.sum_apply] at this
    exact this

/-- **Lemma S6.** arXiv:2609.18865v1, Lemma S6, p. 8. If `p ∈ C_qc` (four inputs, binary outputs)
is synchronous and `F(p, α) = 0` (Eq. (S11)), then there are four orthogonal projections on a
nonzero complex Hilbert space `K` with sum `α I`. -/
theorem solution (p : Behavior (Fin 4) (Fin 4) 2 2) (hp : p ∈ Cqc (Fin 4) (Fin 4))
    (hsync : Synchronous p) (α : ℝ) (hF : Ffun p α = 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      Nontrivial K ∧ ∃ P : Fin 4 → K →L[ℂ] K,
        (∀ i, IsStarProjection (P i)) ∧ ∑ i, P i = (α : ℂ) • (1 : K →L[ℂ] K) := by
  obtain ⟨H, i1, i2, i3, ψ, A, B, hψ, hA, hB, hcomm, hpAB⟩ := hp
  have hsymA : ∀ i x y, ⟪A i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ := fun i x y =>
    (hA i).isSelfAdjoint.isSymmetric x y
  have hsymB : ∀ j x y, ⟪B j x, y⟫_ℂ = ⟪x, B j y⟫_ℂ := fun j x y =>
    (hB j).isSelfAdjoint.isSymmetric x y
  have hidA : ∀ i x, A i (A i x) = A i x := fun i x => by
    rw [← ContinuousLinearMap.mul_apply, (hA i).isIdempotentElem.eq]
  have hidB : ∀ j x, B j (B j x) = B j x := fun j x => by
    rw [← ContinuousLinearMap.mul_apply, (hB j).isIdempotentElem.eq]
  have hcommx : ∀ i j x, A i (B j x) = B j (A i x) := fun i j x => by
    rw [← ContinuousLinearMap.mul_apply, hcomm i j, ContinuousLinearMap.mul_apply]
  have h11 : ∀ i j, (p (1, 1, i, j) : ℂ) = ⟪ψ, A i (B j ψ)⟫_ℂ := by
    intro i j
    rw [hpAB]
    simp [outcomeOp]
  have h10 : ∀ i j, (p (1, 0, i, j) : ℂ) = ⟪ψ, A i ψ⟫_ℂ - ⟪ψ, A i (B j ψ)⟫_ℂ := by
    intro i j
    rw [hpAB]
    simp [outcomeOp, inner_sub_right]
  have h01 : ∀ i j, (p (0, 1, i, j) : ℂ) = ⟪ψ, B j ψ⟫_ℂ - ⟪ψ, A i (B j ψ)⟫_ℂ := by
    intro i j
    rw [hpAB]
    simp [outcomeOp, inner_sub_right]
  have hAB : ∀ i, A i ψ = B i ψ := by
    intro i
    have e1 : ⟪A i ψ, A i ψ⟫_ℂ = ⟪ψ, A i ψ⟫_ℂ := by rw [hsymA, hidA]
    have e2 : ⟪A i ψ, B i ψ⟫_ℂ = ⟪ψ, A i (B i ψ)⟫_ℂ := by rw [hsymA]
    have e3 : ⟪B i ψ, A i ψ⟫_ℂ = ⟪ψ, A i (B i ψ)⟫_ℂ := by rw [hsymB, hcommx]
    have e4 : ⟪B i ψ, B i ψ⟫_ℂ = ⟪ψ, B i ψ⟫_ℂ := by rw [hsymB, hidB]
    have h0 : ⟪A i ψ - B i ψ, A i ψ - B i ψ⟫_ℂ = 0 := by
      have : ⟪A i ψ - B i ψ, A i ψ - B i ψ⟫_ℂ = (p (1, 0, i, i) : ℂ) + (p (0, 1, i, i) : ℂ) := by
        rw [h10, h01, inner_sub_left, inner_sub_right, inner_sub_right, e1, e2, e3, e4]
        ring
      rw [this, (hsync i).1, (hsync i).2]
      simp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hS : (∑ i, A i) ψ = (α : ℂ) • ψ := by
    have hpsi : ⟪ψ, ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ]
      simp
    have hSS : ⟪(∑ i, A i) ψ, (∑ i, A i) ψ⟫_ℂ = ∑ i, ∑ j, (p (1, 1, i, j) : ℂ) := by
      rw [ContinuousLinearMap.sum_apply, sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [h11, hAB j, hsymA]
    have hSψ : ⟪ψ, (∑ i, A i) ψ⟫_ℂ = ∑ i, (p (1, 1, i, i) : ℂ) := by
      rw [ContinuousLinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [h11, ← hAB i, hidA]
    have hψS : ⟪(∑ i, A i) ψ, ψ⟫_ℂ = ∑ i, (p (1, 1, i, i) : ℂ) := by
      rw [ContinuousLinearMap.sum_apply, sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [h11, ← hAB i, hidA, hsymA]
    have h0 : ⟪(∑ i, A i) ψ - (α : ℂ) • ψ, (∑ i, A i) ψ - (α : ℂ) • ψ⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, hSS, hSψ, hψS, hpsi, Complex.conj_ofReal]
      have hF' : ((Ffun p α : ℝ) : ℂ) = 0 := by rw [hF]; simp
      rw [Ffun] at hF'
      push_cast at hF'
      linear_combination hF'
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  exact s6_core ψ A B hψ hA hcomm hAB α hS
