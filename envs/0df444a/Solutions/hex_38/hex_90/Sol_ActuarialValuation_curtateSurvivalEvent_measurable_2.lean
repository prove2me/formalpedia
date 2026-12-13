-- Prove2me | solution 2 for ActuarialValuation.curtateSurvivalEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:41.762935+00:00
-- url     : https://prove2.me/submissions/a028d097-13f8-4397-82e2-5f51c4bb81a8

import Mathlib
import Definitions.hex_47.hex_ab.Def_actuarial_curtateSurvivalEvent
open MeasureTheory
open ActuarialValuation
theorem solution {Ω : Type*} [MeasurableSpace Ω] (K : Ω → ℕ) (hK : Measurable K) (n : ℕ)
    : MeasurableSet (curtateSurvivalEvent K n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold curtateSurvivalEvent; first | fun_prop | continuity | measurability | simp_all | aesop)
