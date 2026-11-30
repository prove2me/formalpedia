-- Prove2me | solution 1 for Kyprianou.Ch06.stableExamplesOfBoundedVariationZeroDriftRegularityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:53:47.622566+00:00
-- url     : https://prove2.me/submissions/8fdd0310-827b-49ae-953d-253e463227bd

import Theorems.hex_d8.hex_18.Thm_Kyprianou_Ch06_WorkerA_symmetricStableHalfWitnessV2
import Theorems.hex_97.hex_4f.Thm_Kyprianou_Ch06_WorkerA_positiveStableHalfWitnessV2
import Mathlib.Tactic.NormNum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution :
  ∃ alpha : Real, 0 < alpha ∧ alpha < 1 ∧
    (∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (X : NNReal → Omega → Real),
        IsProbabilityMeasure P ∧
        IsRealLevyProcess P X ∧
        (∀ t, Measurable (X t)) ∧
        (∀ (t : NNReal) (theta : Real),
          (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
            Complex.exp (↑(-(t : Real) * (|theta| ^ alpha)) : Complex)) ∧
        IsRegularFor P X 0 (Set.Ioi 0) ∧
        IsRegularFor P X 0 (Set.Iio 0) ∧
        (∀ᵐ w ∂P, ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
          ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
            StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n, |X (times i.succ) w - X (times i.castSucc) w|) ≤ C) ∧
        (∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
          IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
          (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0)) ∧
    (∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (X : NNReal → Omega → Real),
        IsProbabilityMeasure P ∧
        IsRealLevyProcess P X ∧
        (∀ t, Measurable (X t)) ∧
        (∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
          Integrable (fun w => Real.exp (-(lambda * X t w))) P ∧
          (∫ w, Real.exp (-(lambda * X t w)) ∂P) =
            Real.exp (-(t : Real) * (lambda ^ alpha))) ∧
        IsRegularFor P X 0 (Set.Ioi 0) ∧
        IsIrregularFor P X 0 (Set.Iio 0) ∧
        (∀ᵐ w ∂P, ∀ t : NNReal, 0 ≤ X t w) ∧
        (∀ᵐ w ∂P, ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
          ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
            StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n, |X (times i.succ) w - X (times i.castSucc) w|) ≤ C) ∧
        (∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
          IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
          (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0)) := by
  exact ⟨(1/2 : Real), by norm_num, by norm_num, WorkerA.symmetricStableHalfWitnessV2, WorkerA.positiveStableHalfWitnessV2⟩
