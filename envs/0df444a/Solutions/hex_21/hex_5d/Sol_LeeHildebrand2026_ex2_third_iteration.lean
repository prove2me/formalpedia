-- Prove2me | solution 1 for LeeHildebrand2026.ex2_third_iteration
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:25:53.450607+00:00
-- url     : https://prove2.me/submissions/ff853224-836f-4d31-9702-e302bf405718

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    IsSampledNash ex2A ex2B {0, 1} Finset.univ ![6/7, 1/7, 0] ![0, 5/6, 1/6] ∧
    rowPay ex2A 2 ![0, 5/6, 1/6] = -13/6 ∧
    rowPay ex2A 2 ![0, 5/6, 1/6] < payoff ex2A ![6/7, 1/7, 0] ![0, 5/6, 1/6] := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_⟩ <;> [fin_cases i <;> simp <;> norm_num; (simp [Fin.sum_univ_three]; norm_num)]
  · refine ⟨fun i => ?_, ?_⟩ <;> [fin_cases i <;> simp <;> norm_num; (simp [Fin.sum_univ_three]; norm_num)]
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; simp at hi
  · intro z hz _; obtain ⟨hn, hs⟩ := hz
    have := hn 0; have := hn 1; have := hn 2
    simp only [Fin.sum_univ_three] at hs
    simp [payoff, Fin.sum_univ_three, ex2A]; norm_num; linarith
  · intro z hz _; obtain ⟨hn, hs⟩ := hz
    have := hn 0; have := hn 1; have := hn 2
    simp only [Fin.sum_univ_three] at hs
    simp [payoff, Fin.sum_univ_three, ex2B]; norm_num; linarith
  · simp [rowPay, Fin.sum_univ_three, ex2A]; norm_num
  · simp [rowPay, payoff, Fin.sum_univ_three, ex2A]; norm_num


