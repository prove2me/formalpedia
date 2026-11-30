-- Prove2me | solution 1 for GrothendieckBessel.finite_moment_constraints_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:35:33.375188+00:00
-- url     : https://prove2.me/submissions/d1fa3215-2e3b-4bf1-9916-baa375d25890

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_7b.hex_69.Thm_GrothendieckBessel_FiniteHermitianPositiveContraction_restrictSubtype
import Theorems.hex_63.hex_56.Thm_GrothendieckBessel_pairCoordinateFinset_fst_mem
import Theorems.hex_53.hex_28.Thm_GrothendieckBessel_pairCoordinateFinset_snd_mem
import Theorems.hex_ec.hex_67.Thm_GrothendieckBessel_pairCoordinateFinset_nonempty_of_nonempty
import Theorems.hex_39.hex_d1.Thm_GrothendieckBessel_diskProductSampleMeasure_moment_of_mem
import Theorems.hex_42.hex_60.Thm_GrothendieckBessel_finite_complex_olevskii_gram_realization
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
    (h : J → J → ℂ)
    (hh : FiniteHermitianPositiveContraction h)
    (S : Finset (J × J)) :
    (⋂ p ∈ S, momentConstraint h p.1 p.2).Nonempty := by
  classical
  by_cases hS_empty : S = ∅
  · subst S
    exact
      ⟨⟨Measure.dirac (fun _ => zeroClosedComplexUnitDisk),
          Measure.dirac.isProbabilityMeasure⟩, by simp; exact Set.mem_univ _⟩
  · let T : Finset J := pairCoordinateFinset S
    have hS_nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS_empty
    have hT_nonempty : T.Nonempty := by
      exact pairCoordinateFinset_nonempty_of_nonempty hS_nonempty
    letI : Nonempty {j // j ∈ T} := by
      rcases hT_nonempty with ⟨j, hj⟩
      exact ⟨⟨j, hj⟩⟩
    have hhT :
        FiniteHermitianPositiveContraction
          (fun a b : {j // j ∈ T} => h a b) :=
      hh.restrictSubtype T
    rcases finite_complex_olevskii_gram_realization
        (fun a b : {j // j ∈ T} => h a b) hhT with
      ⟨a, ha_meas, ha_bound, ha_inner⟩
    let μ : ProbabilityMeasure (ClosedComplexUnitDiskProduct J) :=
      diskProductSampleMeasure T a ha_bound ha_meas
    refine ⟨μ, ?_⟩
    refine mem_iInter.2 ?_
    intro p
    refine mem_iInter.2 ?_
    intro hp
    have hp_fst : p.1 ∈ T := by
      exact pairCoordinateFinset_fst_mem (S := S) hp
    have hp_snd : p.2 ∈ T := by
      exact pairCoordinateFinset_snd_mem (S := S) hp
    change
      ∫ x, diskMomentBCF p.1 p.2 x
          ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) =
        h p.1 p.2
    rw [diskProductSampleMeasure_moment_of_mem
      (T := T) (a := a) (ha_bound := ha_bound) (ha_meas := ha_meas)
      hp_fst hp_snd]
    exact ha_inner ⟨p.1, hp_fst⟩ ⟨p.2, hp_snd⟩
end GrothendieckBessel
