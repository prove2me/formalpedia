-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_4_rank2_drop_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:35:59.016883+00:00
-- url     : https://prove2.me/submissions/3ef626fe-bf82-494c-950a-0e15634f48af

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open CriticalSparseQ2

theorem solution (g1 g2 g3 w1 w2 w3 r1 r2 r3 : Int)
    (h1 : g1 + w1 * w1 = r1 * r1)
    (h2 : g2 + w2 * w2 = r2 * r2)
    (h3 : g3 + w3 * w3 = r3 * r3) :
    ∀ i j : Fin 3,
      dScaled r1 r2 r3 i * g0Mat g1 g2 g3 w1 w2 w3 i j * dScaled r1 r2 r3 j =
        (if i = j then (r1 * r2 * r3) * (r1 * r2 * r3) else 0) -
        uScaled w1 w2 w3 r1 r2 r3 i * uScaled w1 w2 w3 r1 r2 r3 j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dScaled, g0Mat, uScaled]
  all_goals first
    | ring1
    | linear_combination (r2 * r3) * (r2 * r3) * h1
    | linear_combination (r1 * r3) * (r1 * r3) * h2
    | linear_combination (r1 * r2) * (r1 * r2) * h3
