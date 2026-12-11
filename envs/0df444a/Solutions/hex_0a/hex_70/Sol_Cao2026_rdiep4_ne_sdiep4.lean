-- Prove2me | solution 1 for Cao2026.rdiep4_ne_sdiep4
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:50:08.379949+00:00
-- url     : https://prove2.me/submissions/fb2fb046-1645-4a7e-be31-12e6118ddc18

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Theorems.hex_cf.hex_6b.Thm_Cao2026_lemma21_spectrum
import Theorems.hex_20.hex_d3.Thm_Cao2026_lambda4_not_mem_sdiep
import Mathlib

open Cao2026

open Polynomial Matrix in
theorem solution : RDIEP 4 ≠ SDIEP 4 := by
  intro h
  have hD4 : D4 ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [D4]
    · intro i
      fin_cases i <;> simp [D4, Fin.sum_univ_four] <;> norm_num
    · intro j
      fin_cases j <;> simp [D4, Fin.sum_univ_four] <;> norm_num
  have hmem : Λ4 ∈ RDIEP 4 := ⟨D4, hD4, lemma21_spectrum⟩
  rw [h] at hmem
  exact lambda4_not_mem_sdiep hmem
