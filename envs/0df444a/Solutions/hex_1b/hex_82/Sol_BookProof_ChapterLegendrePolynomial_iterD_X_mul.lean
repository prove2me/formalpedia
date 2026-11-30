-- Prove2me | solution 1 for BookProof.ChapterLegendrePolynomial.iterD_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:28:55.060102+00:00
-- url     : https://prove2.me/submissions/118f44d8-d0d7-4c4f-84c9-f99962d6d294

-- Generated from ChapterLegendrePolynomial.lean — solution of BookProof.ChapterLegendrePolynomial.iterD_X_mul
import Mathlib
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Theorems.hex_41.hex_30.Thm_BookProof_ChapterLegendrePolynomial_iterD_X_mul_succ
open BookProof.ChapterLegendrePolynomial




open Polynomial

set_option maxHeartbeats 1000000 in
theorem solution (k : ℕ) (f : ℝ[X]) :
    derivative^[k] (X * f) = X * derivative^[k] f + C (k : ℝ) * derivative^[k-1] f := by

  cases k with
  | zero => simp
  | succ k => simpa using iterD_X_mul_succ k f
