-- Prove2me | solution 1 for SymQStab.Kernel.D_eq_one_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:55:18.484298+00:00
-- url     : https://prove2.me/submissions/4be05ec2-5852-4020-a708-e862f4bb2f64

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ t : ℝ, |t| ≤ 1 → (D t = 1 ↔ |t| = 1) := by 
  intro t ht
  have hiff : D t = 1 ↔ 1 ≤ |t| := by
    have hA : 0 ≤ 1 + Real.sqrt (1 - t ^ 2) := by
      have := Real.sqrt_nonneg (1 - t ^ 2)
      linarith
    have hstep : D t = 1 ↔ Real.sqrt (1 - t ^ 2) = 0 := by
      constructor
      · intro h
        have hval : Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) = 1 := by simpa [D] using h
        have hsq : (Real.sqrt (1 + Real.sqrt (1 - t ^ 2))) ^ 2 = 1 + Real.sqrt (1 - t ^ 2) :=
          Real.sq_sqrt hA
        rw [hval] at hsq
        norm_num at hsq
        linarith
      · intro h
        have h2 : 1 + Real.sqrt (1 - t ^ 2) = 1 := by linarith
        have hval : Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) = 1 := by
          rw [h2]
          norm_num
        simpa [D] using hval
    rw [hstep, Real.sqrt_eq_zero']
    constructor
    · intro h
      have habs : (0 : ℝ) ≤ |t| := abs_nonneg t
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      have h1 : (1 : ℝ) ≤ |t| ^ 2 := by linarith
      nlinarith
    · intro h
      have habs : (0 : ℝ) ≤ |t| := abs_nonneg t
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
  constructor
  · intro h
    rw [hiff] at h
    exact le_antisymm ht h
  · intro h
    rw [hiff]
    exact h.symm.le
