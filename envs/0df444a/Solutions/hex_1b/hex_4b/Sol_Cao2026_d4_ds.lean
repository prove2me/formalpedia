-- Prove2me | solution 1 for Cao2026.d4_ds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:05:03.509791+00:00
-- url     : https://prove2.me/submissions/42037f55-9e07-4a51-aa44-0d16527c2430

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

open Cao2026 in
open Polynomial Matrix in
theorem solution : D4 ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [D4] <;> norm_num
  · fin_cases i <;> simp [D4, Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;> simp [D4, Fin.sum_univ_four] <;> norm_num
