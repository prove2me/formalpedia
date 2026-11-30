-- Prove2me | Definitions.hex_47.hex_1d.Def_Kyprianou_Ch06_certificate_exercise_6_1V2
-- name    : Kyprianou_Ch06_certificate_exercise_6_1V2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T14:45:47.43013+00:00
-- url     : https://prove2.me/theorems/471de370-14b0-5d5c-9937-9d5eb3d021e2
-- title:
--   Corrected full quantified certificate for Exercise 6.1
-- statement:
--   Full corrected Exercise 6.1 proposition on arbitrary measurable probability spaces; includes explicit zero physical drift.
-- source:
--   Kyprianou (2006), Exercise 6.1, printed pp. 174–175.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

def Kyprianou.Ch06.certificate_exercise_6_1V2 : Prop :=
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
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0))


