-- Prove2me | solution 1 for NullConeReplica.normalized_power_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T01:02:41.054294+00:00
-- url     : https://prove2.me/submissions/0897c9f3-b212-4dac-8377-74adf29ac742

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (positive : 0 ≤ A) (contraction : A ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) (mass : 0 < A.trace.re) :
    (A ^ k).trace.re / A.trace.re ^ k ≤ 1 / A.trace.re ^ (k - 1) := by
  have order : A ^ k ≤ A := by
    simpa using (CStarAlgebra.pow_antitone positive contraction
      (show 1 ≤ k by omega))
  have psd : (A - A ^ k).PosSemidef := order
  have tr := (RCLike.nonneg_iff.mp psd.trace_nonneg).1
  have bounded : (A ^ k).trace.re ≤ A.trace.re := by
    simpa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using tr
  have exponents : k - 1 + 1 = k := by omega
  have factor : A.trace.re ^ k = A.trace.re ^ (k - 1) * A.trace.re := by
    rw [← pow_succ, exponents]
  rw [div_le_div_iff₀ (pow_pos mass _) (pow_pos mass _), one_mul, factor]
  exact (mul_le_mul_of_nonneg_right bounded (pow_pos mass _).le).trans_eq (mul_comm _ _)
