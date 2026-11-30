-- Prove2me | solution 1 for GrothendieckBessel.compact_standard_borel_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:50:41.244652+00:00
-- url     : https://prove2.me/submissions/b56da167-50a8-4cba-a5c7-caa7a303198d

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    (J : Type*) [Countable J] :
    CompactSpace (ClosedComplexUnitDiskProduct J) ∧
      StandardBorelSpace (ClosedComplexUnitDiskProduct J) := by
  constructor <;> infer_instance
end GrothendieckBessel
