-- Prove2me | solution 1 for Cao2026.trace_pow_of_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:31:49.349909+00:00
-- url     : https://prove2.me/submissions/57efb8c2-dcb0-482a-925a-365346bb8063

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

open Cao2026

open Polynomial Matrix in
theorem solution {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hsym : S.IsSymm) {Λ : n → ℝ}
    (h : S.charpoly = ∏ i, (X - C (Λ i))) (k : ℕ) : (S ^ k).trace = ∑ i, Λ i ^ k := by
  have hH : S.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  -- the eigenvalues and `Λ` agree as multisets
  have hprod : ∀ f : n → ℝ, (∏ i, (X - C (f i)) : ℝ[X]).roots = Multiset.map f Finset.univ.val := by
    intro f
    rw [Finset.prod_eq_multiset_prod]
    have : Multiset.map (fun i => (X - C (f i) : ℝ[X])) Finset.univ.val =
        Multiset.map (fun a => (X - C a : ℝ[X])) (Multiset.map f Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have hroots : Multiset.map hH.eigenvalues Finset.univ.val = Multiset.map Λ Finset.univ.val := by
    have h1 := hH.charpoly_eq
    rw [h] at h1
    have h2 := congrArg Polynomial.roots h1
    rw [hprod Λ] at h2
    have h3 := hprod hH.eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h2
    rw [h2, h3]
  have hsum : ∑ i, hH.eigenvalues i ^ k = ∑ i, Λ i ^ k := by
    have e1 : ∑ i, hH.eigenvalues i ^ k =
        (Multiset.map (fun a : ℝ => a ^ k) (Multiset.map hH.eigenvalues Finset.univ.val)).sum := by
      rw [Multiset.map_map]; rfl
    have e2 : ∑ i, Λ i ^ k =
        (Multiset.map (fun a : ℝ => a ^ k) (Multiset.map Λ Finset.univ.val)).sum := by
      rw [Multiset.map_map]; rfl
    rw [e1, e2, hroots]
  rw [← hsum]
  have hS := hH.spectral_theorem
  have hpow : S ^ k = Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
      ((diagonal (RCLike.ofReal ∘ hH.eigenvalues)) ^ k) := by
    rw [map_pow, ← hS]
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp
