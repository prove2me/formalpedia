-- Prove2me | solution 1 for MindUploadingTheory.MUT_basis_broadcast_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:06:46.335749+00:00
-- url     : https://prove2.me/submissions/fc2b92f2-54f5-4923-ade1-ec48eb975a9f

import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

open MindUploadingTheory
open scoped BigOperators Matrix ComplexOrder
set_option maxHeartbeats 500000

private theorem p2m_diag_pair {I : Type} [Fintype I] [DecidableEq I]
    (A X : Matrix I I ℂ) :
    (A * Matrix.diagonal (fun i => X i i)).trace =
      (Matrix.diagonal (fun i => A i i) * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem p2m_test_gram {I : Type} [Fintype I] (A B : Matrix I I ℂ)
    (h : ∀ rho, WildeQIT.IsDensityOperator rho → (A * rho).trace.re = 0) :
    (A * (Bᴴ * B)).trace.re = 0 := by
  let X := Bᴴ * B
  have hs : X.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have ht := Complex.nonneg_iff.mp hs.trace_nonneg
  have he : X.trace = (X.trace.re : ℂ) := Complex.ext rfl (by simpa using ht.2.symm)
  by_cases hz : X.trace.re = 0
  · have hzero : X.trace = 0 := he.trans (by rw [hz, Complex.ofReal_zero])
    have : B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero
    simp [this]
  · have hρ : WildeQIT.IsDensityOperator (X.trace.re⁻¹ • X) := by
      refine ⟨hs.smul (inv_nonneg.mpr ht.1), ?_⟩
      rw [Matrix.trace_smul, Complex.real_smul, he, Complex.ofReal_re, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hz, Complex.ofReal_one]
    have hp := h _ hρ
    rw [mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (inv_ne_zero hz)

theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℂ) (hM : M.IsHermitian) :
    ∃ C : WildeQIT.QChannel I (I × I),
      (∀ X, C.apply X = MUT_basisBroadcast X) ∧
      ((∀ rho : Matrix I I ℂ, WildeQIT.IsDensityOperator rho →
        MUT_expectation M (WildeQIT.partialTraceRight (C.apply rho)) =
          MUT_expectation M rho ∧
        MUT_expectation M (WildeQIT.partialTraceLeft (C.apply rho)) =
          MUT_expectation M rho) ↔ MUT_diagonalObservable M) := by
  classical
  let K (i : I) : Matrix (I × I) I ℂ := Matrix.single (i,i) i 1
  let C : WildeQIT.QChannel I (I × I) :=
    { ι := I
      K := K
      complete := by
        simp only [K, Matrix.conjTranspose_single, star_one,
          Matrix.single_mul_single_same, mul_one, Matrix.sum_single_one] }
  have hC (X : Matrix I I ℂ) : C.apply X = MUT_basisBroadcast X := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change (∑ i, K i * X * (K i)ᴴ) (a,b) (c,d) = _
    simp only [K, Matrix.sum_apply, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single a]
    · simp only [MUT_basisBroadcast, Prod.mk.injEq, true_and]
      by_cases h : a = b <;> simp_all
    · intro i _ hi
      split
      · rename_i hp
        exact (hi hp.1.1).elim
      · rfl
    · simp
  have hR (X : Matrix I I ℂ) :
      WildeQIT.partialTraceRight (C.apply X) = Matrix.diagonal (fun i => X i i) := by
    rw [hC]
    ext i j
    change (∑ k : I, if i = k ∧ (i,k) = (j,k) then X i i else 0) = _
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Matrix.diagonal_apply]
  have hL (X : Matrix I I ℂ) :
      WildeQIT.partialTraceLeft (C.apply X) = Matrix.diagonal (fun i => X i i) := by
    rw [hC]
    ext i j
    change (∑ k : I, if k = i ∧ (k,i) = (k,j) then X k k else 0) = _
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Matrix.diagonal_apply]
  refine ⟨C, hC, ?_⟩
  constructor
  · intro h
    let D := Matrix.diagonal (fun i => M i i)
    let H := M - D
    have hd : Dᴴ = D := by
      unfold D
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      exact congrArg (fun A : Matrix I I ℂ => A i i) hM.eq
    have hh : Hᴴ = H := by simp only [H, Matrix.conjTranspose_sub, hM.eq, hd]
    have hz (rho : Matrix I I ℂ) (hrho : WildeQIT.IsDensityOperator rho) :
        (H * rho).trace.re = 0 := by
      have hr := (h rho hrho).1
      rw [hR, MUT_expectation, p2m_diag_pair, MUT_expectation] at hr
      change (D * rho).trace.re = _ at hr
      rw [show H * rho = M * rho - D * rho from sub_mul _ _ _,
        Matrix.trace_sub, Complex.sub_re, hr, sub_self]
    have hp := p2m_test_gram H (H + 1) hz
    have hm := p2m_test_gram H (H - 1) hz
    have he : (H + 1)ᴴ * (H + 1) - (H - 1)ᴴ * (H - 1) = H + H + H + H := by
      have ha : (H + 1)ᴴ = H + 1 := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hh]
      have hs : (H - 1)ᴴ = H - 1 := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh]
      rw [ha, hs]
      noncomm_ring
    have hquad : (H * H).trace.re = 0 := by
      have ht : (H * ((H + 1)ᴴ * (H + 1) - (H - 1)ᴴ * (H - 1))).trace.re = 0 := by
        rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hp, hm, sub_self]
      rw [he] at ht
      simp only [mul_add, Matrix.trace_add, Complex.add_re] at ht
      linarith only [ht]
    have hi := (Complex.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self H).trace_nonneg).2
    have hzero : (Hᴴ * H).trace = 0 := Complex.ext (by simpa only [hh, Complex.zero_re] using hquad) hi.symm
    have hD : M = D := sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero)
    intro i j hij
    rw [hD]
    exact Matrix.diagonal_apply_ne _ hij
  · intro h rho _
    have hd : Matrix.diagonal (fun i => M i i) = M := by
      ext i j
      by_cases hi : i = j
      · subst j; simp
      · rw [Matrix.diagonal_apply_ne _ hi, h i j hi]
    constructor
    · rw [hR, MUT_expectation, p2m_diag_pair, hd, MUT_expectation]
    · rw [hL, MUT_expectation, p2m_diag_pair, hd, MUT_expectation]
