-- Prove2me | solution 1 for Kyprianou.Ch03.levy_shifted_process_measurable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:03:39.17316+00:00
-- url     : https://prove2.me/submissions/965941df-f7f3-42ff-99d8-8fea74a52929
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_ba.hex_c7.Thm_Kyprianou_Ch03_levy_coordinate_measurable

open MeasureTheory ProbabilityTheory
open scoped NNReal

set_option autoImplicit false

/-!
Wormhole: shifted-increment measurability factors through coordinate measurability
(`Measurable.sub`). Field: math.PR. Open leaf: `levy_coordinate_measurable`.
-/

open Kyprianou.Ch03 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (t u : NNReal) :
    Measurable (fun ω : Omega => X (t + u) ω - X t ω) :=
  (levy_coordinate_measurable P X hX (t + u)).sub (levy_coordinate_measurable P X hX t)
