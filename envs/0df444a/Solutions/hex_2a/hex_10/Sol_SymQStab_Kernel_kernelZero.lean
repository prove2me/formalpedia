-- Prove2me | solution 1 for SymQStab.Kernel.kernelZero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T00:35:45.341004+00:00
-- url     : https://prove2.me/submissions/318a29bc-9d2c-434c-9aff-25ffa1d21964

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ (N : ℕ) (x y : Fin N → Bool),
    noiseKernel (N := N) 0 x y = (1 / 2 : ℝ) ^ N := by
  intro N x y
  unfold noiseKernel
  have hstep : ∀ i : Fin N,
      (if x i = y i then (1 + 0) / 2 else (1 - 0) / 2) = (1 / 2 : ℝ) := by
    intro i
    split_ifs <;> norm_num
  rw [Finset.prod_congr rfl (fun i _ => hstep i)]
  simp [Finset.prod_const]
