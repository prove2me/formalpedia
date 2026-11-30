-- Prove2me | solution 1 for block_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:07.104534+00:00
-- url     : https://prove2.me/submissions/0cc79411-e8f9-438f-82b0-afd2ad9818c9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_5a.hex_44.Thm_inner_blockSum

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (u : OrthonormalBasis ι ℂ F)
    (Z : Finset ι) (x : F) :
    let z := ∑ i ∈ Z, ⟪u i, x⟫_ℂ • u i
    (∀ j, ⟪u j, x - z⟫_ℂ = if j ∈ Z then 0 else ⟪u j, x⟫_ℂ) ∧
      ‖x‖ ^ 2 = ‖x - z‖ ^ 2 + ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 = ∑ i ∈ Z, ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
  intro z
  have hz : ∀ j, ⟪u j, z⟫_ℂ = if j ∈ Z then ⟪u j, x⟫_ℂ else 0 := inner_blockSum u Z x
  have hy : ∀ j, ⟪u j, x - z⟫_ℂ = if j ∈ Z then 0 else ⟪u j, x⟫_ℂ := by
    intro j; rw [inner_sub_right, hz]; split_ifs <;> simp
  refine ⟨hy, ?_, ?_⟩
  · have horth : ⟪x - z, z⟫_ℂ = 0 := by
      rw [← u.sum_inner_mul_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← inner_conj_symm, hy, hz]; split_ifs <;> simp
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - z) z horth
    rw [sub_add_cancel] at this
    rw [sq, sq, sq]; exact this
  · rw [← u.sum_sq_norm_inner_right z]
    simp_rw [hz]
    rw [← Finset.sum_subset (Finset.subset_univ Z) (fun j _ hj => by simp [hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [hj]
