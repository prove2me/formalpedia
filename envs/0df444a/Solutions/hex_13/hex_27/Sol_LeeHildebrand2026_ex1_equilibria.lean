-- Prove2me | solution 1 for LeeHildebrand2026.ex1_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:25:51.351867+00:00
-- url     : https://prove2.me/submissions/68f91c0f-2ee4-4dca-a171-6b5ab72d637f

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    (IsNash ex1A ex1B ![0, 0, 0, 1] ![0, 0, 1, 0] ∧
      payoff ex1A ![0, 0, 0, 1] ![0, 0, 1, 0] = 1 ∧ payoff ex1B ![0, 0, 0, 1] ![0, 0, 1, 0] = 1) ∧
    (IsNash ex1A ex1B ![0, 1/3, 0, 2/3] ![0, 1/3, 2/3, 0] ∧
      payoff ex1A ![0, 1/3, 0, 2/3] ![0, 1/3, 2/3, 0] = 1 ∧
      payoff ex1B ![0, 1/3, 0, 2/3] ![0, 1/3, 2/3, 0] = 1) ∧
    (IsNash ex1A ex1B ![0, 2/3, 0, 1/3] ![0, 2/3, 0, 1/3] ∧
      payoff ex1A ![0, 2/3, 0, 1/3] ![0, 2/3, 0, 1/3] = 3 ∧
      payoff ex1B ![0, 2/3, 0, 1/3] ![0, 2/3, 0, 1/3] = 2) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  all_goals first
    | (refine ⟨fun i => ?_, ?_⟩ <;> [fin_cases i <;> simp <;> norm_num; (simp [Fin.sum_univ_four]<;> norm_num)])
    | (intro z hz; obtain ⟨hn, hs⟩ := hz
       have := hn 0; have := hn 1; have := hn 2; have := hn 3
       simp only [Fin.sum_univ_four] at hs
       simp [payoff, Fin.sum_univ_four, ex1A, ex1B]<;> norm_num <;> linarith)
    | (simp [payoff, Fin.sum_univ_four, ex1A, ex1B]<;> norm_num)


