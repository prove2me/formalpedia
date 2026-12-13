-- Prove2me | solution 2 for Rudin.ch11_measurable_limits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:13.322432+00:00
-- url     : https://prove2.me/submissions/1b81c09a-7eac-409e-8b8f-4fe954e385b7

import Mathlib
import Definitions.hex_19.hex_2a.Def_Rudin_ch11_L2

open Filter Topology MeasureTheory
open scoped ENNReal
open Rudin
theorem solution {X : Type*} [MeasurableSpace X] (f : ℕ → X → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => ⨆ n, f n x) ∧
      Measurable (fun x => limsup (fun n => f n x) atTop) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold limsup; try unfold atTop; first | fun_prop | continuity | measurability | simp_all | aesop)
