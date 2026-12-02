-- Prove2me | Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
-- name    : DeGiorgi_LpFunctionToolkit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:32:31.28415+00:00
-- url     : https://prove2.me/theorems/800f18e4-0741-50d7-ad85-cd2dcaf442a4
-- title:
--   Lp Function Toolkit
-- statement:
--   Definitions and structural lemmas for Lp Function Toolkit, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace BareFunction
section General
variable {E : Type*} [NormedAddCommGroup E]
end General
section PiComponent
variable {d : ℕ}
end PiComponent
end BareFunction


