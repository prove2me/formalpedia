-- Prove2me | solution 1 for SymQStab.Half.fullBoundedEq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T00:53:33.186742+00:00
-- url     : https://prove2.me/submissions/7880e7d2-c51e-4e1f-9836-8f24df93dc7f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_16.hex_0c.Thm_SymQStab_Half_regime1Eq
import Theorems.hex_67.hex_4d.Thm_SymQStab_Half_lowMidBoundedEq
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

/--
The equality cases of the half-order inequality are collected from the equality cases of
the same three correlation bands that carry the inequality itself.
-/

theorem solution :
    HalfFullBoundedEq  := by
  intro N f ρ hbal hbdd hρ0 hρ1
  by_cases h1 : |ρ| ≤ 1 / 4
  · exact SymQStab.Half.regime1Eq N f ρ hbal hbdd hρ0 h1
  · by_cases h2 : |ρ| ≤ R_old
    · exact SymQStab.Half.lowMidBoundedEq N f ρ hbal hbdd hρ0 h2
    · have h9 : 9 / 10 ≤ |ρ| := by
        have hR : (9 / 10 : ℝ) ≤ R_old := by
          have hsq : (9 / 10 : ℝ) ^ 2 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by norm_num
          unfold R_old
          have hA : 0 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by
            have := Real.sqrt_nonneg (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)
            linarith
          have hsqA := Real.sq_sqrt hA
          have hn := Real.sqrt_nonneg (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)
          nlinarith
        linarith
      exact SymQStab.Half.highRhoBoundedEq N f ρ hbal hbdd h9 hρ1
