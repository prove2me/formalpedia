-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveKernelWeightedSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:23.720469+00:00
-- url     : https://prove2.me/submissions/e5ca8fc3-ef7c-4b8e-8b46-f4dab777be0b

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
open Kyprianou.Ch05

theorem solution (r : ENNReal) (F : Measure ℝ)
    (x : ℝ) (A B : Set ℝ) :
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n))
      F x A B =
    ∑' n : ℕ, r^(n+1) * renewalJointKernel
      (renewalConvolutionPower F n) F x A B := by
  classical
  unfold renewalJointKernel
  rw [Measure.restrict_sum, lintegral_sum_measure]
  simp_rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext n
  rw [pow_succ']
  ac_rfl
  exact measurableSet_Icc
