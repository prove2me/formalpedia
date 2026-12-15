-- Prove2me | solution 1 for MayersUSQC.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:16:50.599187+00:00
-- url     : https://prove2.me/submissions/1381ff08-2e12-47c4-ba8e-85adaae49b35

import Mathlib
import Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel

open MayersUSQC

theorem solution {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] [DecidableEq Q] [DecidableEq C] (M : GeneralModel Ch Qh Q C dQ)
    (E' : C → Q → Matrix dQ dQ ℂ) (hC2 : M.IsC2 E') (c : C) (q : Q) (hpos : 0 < M.pcq c q) :
    M.probView c q = M.pcq c q * (Matrix.trace (E' c q * M.rhoCQ c q)).re := by
  unfold GeneralModel.probView GeneralModel.rhoCQ
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_inv_cancel_left₀ hpos.ne', Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ch _
  by_cases hch : M.cv ch q = c
  · have he := hC2 ch q
    rw [hch] at he
    rw [if_pos hch, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← he, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro qh _
    by_cases hq : M.qv ch qh = q <;> simp [hq, hch]
  · rw [if_neg hch]
    apply Finset.sum_eq_zero
    intro qh _
    by_cases hq : M.qv ch qh = q <;> simp [hq, hch]
