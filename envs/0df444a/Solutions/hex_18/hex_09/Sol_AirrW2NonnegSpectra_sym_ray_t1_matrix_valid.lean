-- Prove2me | solution 1 for AirrW2NonnegSpectra.sym_ray_t1_matrix_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:20.263531+00:00
-- url     : https://prove2.me/submissions/b5851a23-7743-4ec9-9f1f-d1a987767df2

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra

open Matrix Polynomial Finset
open AirrW2NonnegSpectra

theorem solution :
    IsSymNonnegMatrix witnessSymT1 ∧ witnessSymT1.trace = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessSymT1] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessSymT1]
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_five, witnessSymT1]
    norm_num
