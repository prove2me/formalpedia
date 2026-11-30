-- Prove2me | solution 1 for GrothendieckBessel.unitIntervalRealizedCoordinate_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:21:15.86444+00:00
-- url     : https://prove2.me/submissions/b595bd6e-dad9-44cf-b7fc-c6b944bd0b1f

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization

set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    {g : I → ClosedComplexUnitDiskProduct J}
    (hg_meas : Measurable g) (j : J) :
    AEStronglyMeasurable (unitIntervalRealizedCoordinate g j) (μOn unitInterval) := by
  have hcoord : Measurable fun x : I => ((g x j : ClosedComplexUnitDisk) : ℂ) := by
    measurability
  have hext : Measurable (unitIntervalRealizedCoordinate g j) := by
    exact unitInterval.measurableEmbedding_coe.measurable_extend hcoord measurable_const
  exact hext.aestronglyMeasurable
end GrothendieckBessel
