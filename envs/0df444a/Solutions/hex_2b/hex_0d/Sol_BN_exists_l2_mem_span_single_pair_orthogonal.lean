-- Prove2me | solution 1 for BN.exists_l2_mem_span_single_pair_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:57:53.023668+00:00
-- url     : https://prove2.me/submissions/42dbc46b-04d6-4a40-9a36-e7e76c876cf8

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_06.hex_b0.Thm_BN_euclInner_smul_right
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    ∃ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) ∧
        ∑ k, x k ^ 2 = 1 ∧
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
            ⟨0, Fintype.card_pos⟩)
          (toLp 2 x) = 0 := by
  let b := (isSymmetric_toEuclideanLin_iff (A := A)).mpr hA |>.eigenvectorBasis
    finrank_euclideanSpace
  let u := ofLp (b ⟨0, Fintype.card_pos⟩)
  let y : n → ℝ :=
    if u i = 0 ∧ u j = 0 then Pi.single i (1 : ℝ)
    else u j • Pi.single i (1 : ℝ) + (-u i) • Pi.single j (1 : ℝ)
  have hyW : y ∈ Submodule.span ℝ
      ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) := by
    dsimp [y]
    split_ifs
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hy0 : y ≠ 0 := by
    dsimp [y]
    split_ifs with hu
    · intro hy
      simpa using congrFun hy i
    · intro hy
      have hi := congrFun hy i
      have hj := congrFun hy j
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm] at hi hj
      exact hu ⟨hj, hi⟩
  have hysum : ∑ k, y k ^ 2 ≠ 0 := by
    intro h
    apply hy0
    ext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h k
      (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hk
  have hysum0 : 0 < ∑ k, y k ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) hysum.symm
  let s := Real.sqrt (∑ k, y k ^ 2)
  let x : n → ℝ := s⁻¹ • y
  refine ⟨x, Submodule.smul_mem _ _ hyW, ?_, ?_⟩
  · change ∑ k, (s⁻¹ * y k) ^ 2 = 1
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hysum0), inv_mul_cancel₀ hysum]
  · have hyorth : euclInner (b ⟨0, Fintype.card_pos⟩) (toLp 2 y) = 0 := by
      have huE : toLp 2 u = b ⟨0, Fintype.card_pos⟩ := by
        simp [u]
      have hinner : euclInner (toLp 2 u) (toLp 2 y) = y ⬝ᵥ u :=
        EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ) u y
      rw [← huE, hinner]
      dsimp [y]
      split_ifs with hu
      · simp [dotProduct, Pi.single_apply, hu.1]
      · simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
        rw [Finset.sum_add_distrib]
        simp [Pi.single_apply, mul_ite]
        ring
    have hxE : toLp 2 x = s⁻¹ • toLp 2 y := by
      simp [x]
    rw [hxE, euclInner_smul_right, hyorth, mul_zero]
end BN
