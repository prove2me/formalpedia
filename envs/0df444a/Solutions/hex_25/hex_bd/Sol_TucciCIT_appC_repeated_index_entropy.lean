-- Prove2me | solution 1 for TucciCIT.appC_repeated_index_entropy
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:53:07.74411+00:00
-- url     : https://prove2.me/submissions/bd06442c-1814-489b-8b16-d7ad08e5a4d7

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open QAlgorithms

namespace P2MAux
open Matrix Polynomial

lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_mul_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold vnEntropy
  rw [trace_cfc_eq A hH]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma vn_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]

lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

/-- sum over eigenvalues via roots of charpoly -/
lemma sum_eig_roots {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = (A.charpoly.roots.map (fun z => g z.re)).sum := by
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [h2]
  simp [Multiset.map_map]

lemma vn_eq_of_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly * (Polynomial.X : Polynomial ℂ) ^ Fintype.card κ =
      B.charpoly * (Polynomial.X : Polynomial ℂ) ^ Fintype.card ι) :
    vnEntropy A = vnEntropy B := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  rw [vn_mul_log A hA, vn_mul_log B hB, sum_eig_roots A hA, sum_eig_roots B hB]
  have hroots := congrArg Polynomial.roots h
  have hAm : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hBm : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hAm (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_mul (mul_ne_zero hBm (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => Real.negMulLog z.re)).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, Real.negMulLog_zero,
    smul_zero, add_zero] at h3
  exact h3


end P2MAux

open Matrix
open scoped ComplexOrder

theorem solution {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) :
    vnEntropy (Matrix.of fun i j : A × A => if i.1 = i.2 ∧ j.1 = j.2 then ρ i.1 j.1 else 0) =
      vnEntropy ρ := by
  set P : Matrix (A × A) A ℂ := Matrix.of fun i a => if i = (a, a) then 1 else 0 with hP
  have hPP : Pᴴ * P = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hP, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (a, a)]
    · by_cases h : a = b <;> simp [h]
    · intro i _ hi
      by_cases h : i = (a, a)
      · exact absurd h hi
      · simp [h]
    · simp
  have hR : (Matrix.of fun i j : A × A => if i.1 = i.2 ∧ j.1 = j.2 then ρ i.1 j.1 else 0) =
      P * (ρ * Pᴴ) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hP, Prod.mk.injEq]
    by_cases h1 : i1 = i2 <;> by_cases h2 : j1 = j2 <;> subst_vars <;> simp [*]
    all_goals first | (symm; apply Finset.sum_eq_zero; intro x _; split_ifs <;> simp_all) | skip
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hRH : (P * (ρ * Pᴴ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
  rw [hR]
  apply P2MAux.vn_eq_of_charpoly _ _ hRH hH
  have := Matrix.charpoly_mul_comm' P (ρ * Pᴴ)
  have h2 : ρ * Pᴴ * P = ρ := by rw [Matrix.mul_assoc, hPP, Matrix.mul_one]
  rw [mul_comm, this, h2, mul_comm]
