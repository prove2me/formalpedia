-- Prove2me | solution 1 for QDriftCompiler.lambda_le_L_mul_Lambda
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-11T03:55:52.658049+00:00
-- url     : https://prove2.me/submissions/5a6aa1c4-854a-4731-b034-3e47a2460d9c

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal
open QDriftCompiler QAlgorithms

noncomputable section

theorem solution {L : ℕ} [NeZero L] (h : Fin L → ℝ) (hh : ∀ j, 0 < h j) :
    lam h ≤ (L : ℝ) * maxWeight h := by
  unfold lam maxWeight
  calc ∑ j, h j
      ≤ ∑ _j : Fin L, Finset.univ.sup' Finset.univ_nonempty h :=
        Finset.sum_le_sum fun j _ => Finset.le_sup' h (Finset.mem_univ j)
    _ = (L : ℝ) * Finset.univ.sup' Finset.univ_nonempty h := by
        simp [Finset.sum_const, nsmul_eq_mul]
