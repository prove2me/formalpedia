-- Prove2me | Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
-- name    : Lean_Code_ProbabilityMoments
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:05:21.928071+00:00
-- url     : https://prove2.me/theorems/65afd669-2ba7-586f-be89-07707076dafc
-- title:
--   Probability Moments
-- statement:
--   Definitions and structural lemmas for Probability Moments, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last


set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
namespace GrothendieckBessel
abbrev ClosedComplexUnitDisk : Type :=
  Metric.closedBall (0 : ℂ) 1
abbrev ClosedComplexUnitDiskProduct (J : Type*) : Type _ :=
  J → ClosedComplexUnitDisk
instance closedComplexUnitDisk_compactSpace : CompactSpace ClosedComplexUnitDisk :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
instance closedComplexUnitDisk_standardBorelSpace :
    StandardBorelSpace ClosedComplexUnitDisk :=
  MeasurableSet.standardBorel Metric.isClosed_closedBall.measurableSet
instance closedComplexUnitDisk_nonempty : Nonempty ClosedComplexUnitDisk :=
  ⟨⟨0, by simp⟩⟩
def Complex.toClosedUnitDisk (z : ℂ) (hz : ‖z‖ ≤ 1) : ClosedComplexUnitDisk :=
  ⟨z, by simpa [ClosedComplexUnitDisk] using (mem_closedBall_zero_iff.mpr hz)⟩
def zeroClosedComplexUnitDisk : ClosedComplexUnitDisk :=
  Complex.toClosedUnitDisk 0 (by simp)
def diskMomentBCF {J : Type*} [Countable J] (j k : J) :
    ClosedComplexUnitDiskProduct J →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    { toFun := fun x : ClosedComplexUnitDiskProduct J =>
        ((x j : ClosedComplexUnitDisk) : ℂ) *
          star (((x k : ClosedComplexUnitDisk) : ℂ))
      continuous_toFun := by
        exact ((continuous_subtype_val.comp (continuous_apply j)).mul
          (continuous_star.comp
            (continuous_subtype_val.comp (continuous_apply k)))) }
def momentConstraint
    {J : Type*} [Countable J] (h : J → J → ℂ) (j k : J) :
    Set (ProbabilityMeasure (ClosedComplexUnitDiskProduct J)) :=
  {μ | ∫ x, diskMomentBCF j k x ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) =
    h j k}
def pairCoordinateFinset {J : Type*} [DecidableEq J]
    (S : Finset (J × J)) : Finset J :=
  S.image Prod.fst ∪ S.image Prod.snd
theorem μOn_unitInterval_isProbabilityMeasure :
    IsProbabilityMeasure (μOn unitInterval) := by
  constructor
  rw [μOn, Measure.restrict_apply_univ]
  simp [unitInterval, Real.volume_Icc]
def diskProductSample
    {J : Type*} [DecidableEq J]
    (T : Finset J)
    (a : {j // j ∈ T} → ℝ → ℂ)
    (ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1) :
    ℝ → ClosedComplexUnitDiskProduct J := by
  classical
  exact fun t j =>
    if hj : j ∈ T then
      if ht : t ∈ unitInterval then
        Complex.toClosedUnitDisk (a ⟨j, hj⟩ t) (ha_bound ⟨j, hj⟩ t ht)
      else
        zeroClosedComplexUnitDisk
    else
      zeroClosedComplexUnitDisk
theorem diskProductSample_aemeasurable
    {J : Type*} [Countable J] [DecidableEq J]
    {T : Finset J}
    {a : {j // j ∈ T} → ℝ → ℂ}
    {ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1}
    (ha_meas : ∀ j, AEStronglyMeasurable (a j) (μOn unitInterval)) :
    AEMeasurable (diskProductSample T a ha_bound) (μOn unitInterval) := by
  classical
  refine aemeasurable_pi_lambda _ ?_
  intro j
  by_cases hj : j ∈ T
  · have hraw :
        AEMeasurable
          (fun t => if ht : t ∈ unitInterval then a ⟨j, hj⟩ t else 0)
          (μOn unitInterval) := by
      refine (ha_meas ⟨j, hj⟩).aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [ht]
    have hsub :
        AEMeasurable
          (fun t =>
            Complex.toClosedUnitDisk
              (if ht : t ∈ unitInterval then a ⟨j, hj⟩ t else 0)
              (by
                by_cases ht : t ∈ unitInterval
                · simpa [ht] using ha_bound ⟨j, hj⟩ t ht
                · simp [ht]))
          (μOn unitInterval) :=
      AEMeasurable.subtype_mk hraw
    refine hsub.congr ?_
    filter_upwards with t
    by_cases ht : t ∈ unitInterval
    · simp [diskProductSample, hj, ht, Complex.toClosedUnitDisk]
    · simp [diskProductSample, hj, ht, zeroClosedComplexUnitDisk,
        Complex.toClosedUnitDisk]
  · have hconst :
        AEMeasurable (fun _ : ℝ => zeroClosedComplexUnitDisk)
          (μOn unitInterval) :=
      measurable_const.aemeasurable
    refine hconst.congr ?_
    filter_upwards with t
    simp [diskProductSample, hj]
def diskProductSampleMeasure
    {J : Type*} [Countable J] [DecidableEq J]
    (T : Finset J)
    (a : {j // j ∈ T} → ℝ → ℂ)
    (ha_bound : ∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1)
    (ha_meas : ∀ j, AEStronglyMeasurable (a j) (μOn unitInterval)) :
    ProbabilityMeasure (ClosedComplexUnitDiskProduct J) := by
  letI : IsProbabilityMeasure (μOn unitInterval) :=
    μOn_unitInterval_isProbabilityMeasure
  exact
    ⟨Measure.map (diskProductSample T a ha_bound) (μOn unitInterval),
      (μOn unitInterval).isProbabilityMeasure_map
        (diskProductSample_aemeasurable (T := T) (a := a)
          (ha_bound := ha_bound) ha_meas)⟩
end GrothendieckBessel


