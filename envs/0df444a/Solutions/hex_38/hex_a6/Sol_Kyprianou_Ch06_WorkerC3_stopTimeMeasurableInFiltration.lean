-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.stopTimeMeasurableInFiltration
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:41:36.78174+00:00
-- url     : https://prove2.me/submissions/0d482317-2064-462c-af9a-0fdb68b0fa2b

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory
open scoped NNReal
open Kyprianou.Ch06
set_option autoImplicit false



theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T) :
    Measurable T := by
  apply measurable_of_Iic
  intro x
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe t => exact hF.2 t _ (hT t)
