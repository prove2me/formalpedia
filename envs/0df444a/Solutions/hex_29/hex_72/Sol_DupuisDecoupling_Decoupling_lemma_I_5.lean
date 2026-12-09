-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_I_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:27:14.926001+00:00
-- url     : https://prove2.me/submissions/177c38ea-65b4-400e-93dc-375cb10e27a8

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

open DupuisDecoupling.Decoupling in
theorem solution {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    (M : Matrix B A ℂ) (N : Matrix C B ℂ) :
    hsNorm (N * M) ≤ hsNorm N * opNorm M := by
  classical
  have hs : ∀ {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℂ),
      (Xᴴ * X).trace.re = ∑ i, ∑ j, Complex.normSq (X i j) := by
    intro m n _ _ X
    simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm]
    simp [Complex.normSq_apply, Complex.mul_re]
  open scoped Matrix.Norms.L2Operator in
  have key : ∀ c : C, ∑ a, Complex.normSq ((N * M) c a) ≤ ‖M‖ ^ 2 * ∑ b, Complex.normSq (N c b) := by
    intro c
    set x : EuclideanSpace ℂ B := (WithLp.equiv 2 (B → ℂ)).symm (fun b => star (N c b)) with hx
    have h := l2_opNorm_mulVec Mᴴ x
    rw [l2_opNorm_conjTranspose] at h
    have e1 : ‖(EuclideanSpace.equiv A ℂ).symm (Mᴴ *ᵥ x)‖ ^ 2 = ∑ a, Complex.normSq ((N * M) c a) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      apply Finset.sum_congr rfl; intro a _
      rw [Complex.normSq_eq_norm_sq, ← norm_star ((N * M) c a)]
      congr 2
      simp [mulVec, dotProduct, mul_apply, x, mul_comm]
    have e2 : ‖x‖ ^ 2 = ∑ b, Complex.normSq (N c b) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      apply Finset.sum_congr rfl; intro b _
      simp [x, Complex.normSq_eq_norm_sq]
    rw [← e1, ← e2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold hsNorm opNorm
  rw [hs, hs]
  have hM : 0 ≤ ‖M‖ := norm_nonneg _
  rw [show ‖M‖ = Real.sqrt (‖M‖ ^ 2) from (Real.sqrt_sq hM).symm, ← Real.sqrt_mul]
  · apply Real.sqrt_le_sqrt
    rw [mul_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => key c
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
