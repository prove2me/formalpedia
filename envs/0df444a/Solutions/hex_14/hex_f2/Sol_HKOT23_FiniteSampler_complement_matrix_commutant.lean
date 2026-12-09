-- Prove2me | solution 1 for HKOT23.FiniteSampler.complement_matrix_commutant
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:40.748012+00:00
-- url     : https://prove2.me/submissions/544280d3-eafd-4928-97c4-52422da83e76

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix
open scoped Kronecker

theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (j₀ : J) (M : Matrix (I × J) (I × J) ℂ)
    (comm : ∀ F : Matrix J J ℂ, M * ((1 : Matrix I I ℂ) ⊗ₖ F) =
      ((1 : Matrix I I ℂ) ⊗ₖ F) * M) :
    M = (Matrix.of (fun i j => M (i,j₀) (j,j₀))) ⊗ₖ (1 : Matrix J J ℂ) := by
  classical
  have E (i j : I) (x y a b : J) :
      (if y=b then M (i,x) (j,a) else 0) = if x=a then M (i,b) (j,y) else 0 := by
    let F : Matrix J J ℂ := Matrix.single a b 1
    have H := congrArg (fun N : Matrix (I × J) (I × J) ℂ => N (i,x) (j,y)) (comm F)
    have hL : (M * ((1 : Matrix I I ℂ) ⊗ₖ F)) (i,x) (j,y) =
        if y=b then M (i,x) (j,a) else 0 := by
      rw [Matrix.mul_apply,Fintype.sum_prod_type]
      by_cases hy : y=b
      · simp [F,hy,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
          mul_ite,ite_mul,Finset.sum_ite_irrel,eq_comm]
      · simp [F,hy,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
          mul_ite,ite_mul,Finset.sum_ite_irrel,eq_comm]
    have hR : (((1 : Matrix I I ℂ) ⊗ₖ F) * M) (i,x) (j,y) =
        if x=a then M (i,b) (j,y) else 0 := by
      rw [Matrix.mul_apply,Fintype.sum_prod_type]
      by_cases hx : x=a
      · simp [F,hx,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
          mul_ite,ite_mul,Finset.sum_ite_irrel,eq_comm]
      · simp [F,hx,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
          mul_ite,ite_mul,Finset.sum_ite_irrel,eq_comm]
    exact hL.symm.trans (H.trans hR)
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : x=y
  · subst y
    have H := E i j x j₀ x j₀
    simpa [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply] using H
  · have H := E i j x j₀ y j₀
    simpa [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,h] using H
