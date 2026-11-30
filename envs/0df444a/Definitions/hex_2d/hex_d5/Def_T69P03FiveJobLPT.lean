-- Prove2me | Definitions.hex_2d.hex_d5.Def_T69P03FiveJobLPT
-- name    : T69P03FiveJobLPT
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:14:29.122125+00:00
-- url     : https://prove2.me/theorems/2dd50545-16c7-54ae-9f4d-1e35c19afcd3
-- title:
--   Five-job longest-processing-time scheduling on two machines
-- statement:
--   Defines positive sorted job vectors, the exact deterministic greedy schedule, the makespan of an arbitrary assignment to two machines, the attained global optimum, and positive scaled copies of the tight multiset. The target compares the greedy and optimal makespans without assuming the equality case.
-- source:
--   P03 candidate event P03:323; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section

namespace FiveJobLPT

abbrev Jobs := Fin 5 → ℝ

def PositiveAndSorted (w : Jobs) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i j : Fin 5, i ≤ j → w j ≤ w i)

def greedyStep (load : ℝ × ℝ) (weight : ℝ) : ℝ × ℝ :=
  if load.1 ≤ load.2 then (load.1 + weight, load.2)
  else (load.1, load.2 + weight)

def greedyLoad (w : Jobs) : ℝ × ℝ :=
  [w 0, w 1, w 2, w 3, w 4].foldl greedyStep (0, 0)

def greedyMakespan (w : Jobs) : ℝ :=
  max (greedyLoad w).1 (greedyLoad w).2

def scheduleMakespan (w : Jobs) (slot : Fin 5 → Bool) : ℝ :=
  max (∑ i : Fin 5, if slot i then w i else 0)
    (∑ i : Fin 5, if slot i then 0 else w i)

def IsOptimal (w : Jobs) (opt : ℝ) : Prop :=
  (∃ slot : Fin 5 → Bool, scheduleMakespan w slot = opt) ∧
    ∀ slot : Fin 5 → Bool, opt ≤ scheduleMakespan w slot

def ScaledTightInstance (w : Jobs) : Prop :=
  ∃ t : ℝ, 0 < t ∧ w 0 = 3 * t ∧ w 1 = 3 * t ∧
    w 2 = 2 * t ∧ w 3 = 2 * t ∧ w 4 = 2 * t

end FiveJobLPT


