-- Prove2me | solution 1 for finrank_ker_sub_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:17.149951+00:00
-- url     : https://prove2.me/submissions/f9ef810d-593d-4f4c-87b4-cd8fecf20892

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ F) (T : F →L[ℂ] F) (z : ι → ℂ) (he : ∀ k, T (e k) = z k • e k)
    (c : ℂ) :
    finrank ℂ (LinearMap.ker ((T - c • 1 : F →L[ℂ] F) : F →ₗ[ℂ] F)) =
      (Finset.univ.filter (fun k => z k = c)).card := by
  set S := Finset.univ.filter (fun k => z k = c)
  have hS : LinearMap.ker ((T - c • 1 : F →L[ℂ] F) : F →ₗ[ℂ] F) =
      Submodule.span ℂ (e '' (S : Set ι)) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at hx
      have hTx : T x = ∑ k, (⟪e k, x⟫_ℂ * z k) • e k := by
        conv_lhs => rw [← e.sum_repr' x]
        simp [map_sum, map_smul, he, smul_smul]
      have hcoord : ∀ j, z j ≠ c → ⟪e j, x⟫_ℂ = 0 := by
        intro j hj
        have h1 : ⟪e j, T x⟫_ℂ = ⟪e j, x⟫_ℂ * z j := by
          rw [hTx]; exact e.orthonormal.inner_right_fintype _ j
        rw [hx, inner_smul_right] at h1
        have : (z j - c) * ⟪e j, x⟫_ℂ = 0 := by linear_combination -h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) hj
        · exact h
      have hx' : x = ∑ k ∈ S, ⟪e k, x⟫_ℂ • e k := by
        conv_lhs => rw [← e.sum_repr' x]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro j _ hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hcoord j hj]
      rw [hx']
      exact Submodule.sum_mem _ fun k hk =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
      simp [he, hk]
  rw [hS, Set.image_eq_range, finrank_span_eq_card]
  · simp
  · exact (e.orthonormal.linearIndependent).comp _ Subtype.val_injective
