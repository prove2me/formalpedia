-- Prove2me | solution 1 for Gleason.ProjectionPackage.exists_orthonormal_triple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:01:38.986129+00:00
-- url     : https://prove2.me/submissions/c1aab9e2-6787-4b41-addf-d9239084ab7d

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (hN : 3 ≤ N) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) :
    ∃ z : EuclideanSpace ℂ (Fin N), Orthonormal ℂ ![x, y, z] := by
  classical
  obtain ⟨hx, hy, hxy'⟩ := orthonormal_pair_iff.mp hxy
  have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxy', map_zero]
  have hne : x ≠ y := by
    intro h
    rw [h, inner_self_eq_norm_sq_to_K, hy] at hxy'
    simp at hxy'
  have hset : Orthonormal ℂ ((↑) : ({x, y} : Set (EuclideanSpace ℂ (Fin N))) →
      EuclideanSpace ℂ (Fin N)) := by
    rw [orthonormal_subtype_iff_ite]
    intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · simp [inner_self_eq_norm_sq_to_K, hx]
    · simp [hxy', hne]
    · simp [hyx, hne.symm]
    · simp [inner_self_eq_norm_sq_to_K, hy]
  obtain ⟨u, b, hsub, hb⟩ := hset.exists_orthonormalBasis_extension
  have hcard : u.card = N := by
    have := Module.finrank_eq_card_basis b.toBasis
    rw [finrank_euclideanSpace_fin, Fintype.card_coe] at this
    exact this.symm
  have hxu : x ∈ u := hsub (by simp)
  have hyu : y ∈ u := hsub (by simp)
  have hrest : (u \ {x, y}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption)]
    have : ({x, y} : Finset (EuclideanSpace ℂ (Fin N))).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz⟩ := hrest
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨hzu, hzx, hzy⟩ := hz
  have hbo := b.orthonormal
  rw [hb, orthonormal_subtype_iff_ite] at hbo
  refine ⟨z, ?_⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk]
  · simp [inner_self_eq_norm_sq_to_K, hx]
  · simpa using hxy'
  · have := hbo x hxu z hzu
    simpa [Ne.symm hzx] using this
  · simpa [hne.symm] using hyx
  · simp [inner_self_eq_norm_sq_to_K, hy]
  · have := hbo y hyu z hzu
    simpa [Ne.symm hzy] using this
  · have := hbo z hzu x hxu
    simpa [hzx] using this
  · have := hbo z hzu y hyu
    simpa [hzy] using this
  · have := hbo z hzu z hzu
    simpa using this
end Gleason.ProjectionPackage
