-- Prove2me | solution 1 for Cao2026.lambda4_not_mem_sdiep
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:48:47.24529+00:00
-- url     : https://prove2.me/submissions/82b7d5ea-635f-4418-851e-aa3f0a30087c

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Theorems.hex_08.hex_75.Thm_Cao2026_trace_pow_of_charpoly
import Theorems.hex_20.hex_59.Thm_Cao2026_prop22
import Mathlib

open Cao2026

open Polynomial Matrix in
theorem solution : Λ4 ∉ SDIEP 4 := by
  rintro ⟨M, hDS, hsym, hch⟩
  have hrr : Real.sqrt 209 * Real.sqrt 209 = 209 := Real.mul_self_sqrt (by norm_num)
  have h1 := trace_pow_of_charpoly hsym hch 1
  have h2 := trace_pow_of_charpoly hsym hch 2
  have h3 := trace_pow_of_charpoly hsym hch 3
  rw [Fin.sum_univ_four] at h1 h2 h3
  simp only [Λ4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pow_one] at h1 h2 h3
  refine prop22 M hDS hsym ⟨?_, ?_, ?_⟩
  · rw [h1]; ring
  · rw [h2]; linear_combination (1/200 : ℝ) * hrr
  · rw [h3]; linear_combination (-18/8000 : ℝ) * hrr
