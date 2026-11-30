-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.renewalCellKernelLeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:39.700374+00:00
-- url     : https://prove2.me/submissions/81d70b42-69e8-4991-8491-01ad3d52b17b

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05

theorem solution
    (V F : Measure ℝ) [IsProbabilityMeasure V] [IsProbabilityMeasure F]
    (x : ℝ) (A B : Set ℝ) :
    renewalJointKernel V F x A B ≤ 1 := by
  classical
  unfold renewalJointKernel
  calc
    _ ≤ ∫⁻ _v in Icc (0 : ℝ) x, (1 : ENNReal) ∂V := by
      apply lintegral_mono
      intro v
      calc
        _ ≤ ∫⁻ _z in Ioi (x-v), (1 : ENNReal) ∂F := by
          apply lintegral_mono
          intro z
          change (if z-(x-v) ∈ A ∧ x-v ∈ B then (1 : ENNReal) else 0) ≤ 1
          split <;> simp
        _ ≤ 1 := by
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
          exact prob_le_one
    _ ≤ 1 := by
      simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact prob_le_one
