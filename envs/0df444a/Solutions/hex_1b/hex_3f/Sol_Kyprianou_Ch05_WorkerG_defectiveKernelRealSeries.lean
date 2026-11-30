-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveKernelRealSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:22.008451+00:00
-- url     : https://prove2.me/submissions/8f482b42-171c-4b12-82a9-23d294dcbfd2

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
import Theorems.hex_c4.hex_a6.Thm_Kyprianou_Ch04_convolutionPowerPreservesProbability
import Theorems.hex_2b.hex_c1.Thm_Kyprianou_Ch05_WorkerG_renewalCellKernelLeOne

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05

theorem solution
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (x : ℝ) (A B : Set ℝ) :
    (ENNReal.ofReal r * renewalJointKernel
      (Measure.sum (fun n : ℕ => (ENNReal.ofReal r)^n • renewalConvolutionPower F n))
      F x A B).toReal =
    r * ∑' n : ℕ, r^n * (renewalJointKernel (renewalConvolutionPower F n) F x A B).toReal := by
  let q := ENNReal.ofReal r
  have hq : q < 1 := by
    simpa [q] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
  have hCell (n : ℕ) : renewalJointKernel (renewalConvolutionPower F n) F x A B ≤ 1 := by
    let : IsProbabilityMeasure (renewalConvolutionPower F n) :=
      Kyprianou.Ch04.convolutionPowerPreservesProbability F n
    exact Kyprianou.Ch05.WorkerG.renewalCellKernelLeOne _ F x A B
  have hfinite (n : ℕ) : q^n * renewalJointKernel (renewalConvolutionPower F n) F x A B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ne_of_lt (hq.trans ENNReal.one_lt_top)))
      (ne_of_lt ((hCell n).trans_lt ENNReal.one_lt_top))
  change (q * renewalJointKernel _ F x A B).toReal = _
  unfold renewalJointKernel
  rw [ENNReal.toReal_mul, Measure.restrict_sum, lintegral_sum_measure]
  simp_rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  simp only [renewalJointKernel, q] at hfinite
  rw [ENNReal.tsum_toReal_eq hfinite]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, q, ENNReal.toReal_ofReal hr]
  exact measurableSet_Icc
