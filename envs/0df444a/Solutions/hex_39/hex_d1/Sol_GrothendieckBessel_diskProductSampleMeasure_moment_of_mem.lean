-- Prove2me | solution 1 for GrothendieckBessel.diskProductSampleMeasure_moment_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:27:05.966832+00:00
-- url     : https://prove2.me/submissions/624d4610-ebd2-4ec8-a04e-4688f2afb9bd

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_5e.hex_d6.Thm_GrothendieckBessel_diskProductSample_of_mem
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J] [DecidableEq J]
    {T : Finset J}
    {a : {j // j ∈ T} → ℝ → ℂ}
    {ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1}
    {ha_meas : ∀ j, AEStronglyMeasurable (a j) (μOn unitInterval)}
    {j k : J} (hj : j ∈ T) (hk : k ∈ T) :
    ∫ x, diskMomentBCF j k x
        ∂((diskProductSampleMeasure T a ha_bound ha_meas :
          ProbabilityMeasure (ClosedComplexUnitDiskProduct J)) :
          Measure (ClosedComplexUnitDiskProduct J)) =
      l2InnerOn unitInterval (a ⟨j, hj⟩) (a ⟨k, hk⟩) := by
  change
    ∫ x, diskMomentBCF j k x
        ∂Measure.map (diskProductSample T a ha_bound) (μOn unitInterval) =
      ∫ x, a ⟨j, hj⟩ x * star (a ⟨k, hk⟩ x) ∂μOn unitInterval
  rw [MeasureTheory.integral_map
    (diskProductSample_aemeasurable (T := T) (a := a)
      (ha_bound := ha_bound) ha_meas)
    (by
      exact (diskMomentBCF j k).continuous.measurable.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp [diskMomentBCF, diskProductSample_of_mem (T := T) (a := a)
    (ha_bound := ha_bound) hj ht,
    diskProductSample_of_mem (T := T) (a := a) (ha_bound := ha_bound) hk ht]
end GrothendieckBessel
