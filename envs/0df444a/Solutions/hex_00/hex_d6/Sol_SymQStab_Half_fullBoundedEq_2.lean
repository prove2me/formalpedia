-- Prove2me | solution 2 for SymQStab.Half.fullBoundedEq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:03.040871+00:00
-- url     : https://prove2.me/submissions/87461543-d3b6-49ea-9606-749b2bca1adf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_67.hex_4d.Thm_SymQStab_Half_lowMidBoundedEq
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma nine_tenths_le_R_old : (9 / 10 : ℝ) ≤ R_old := by
  unfold R_old
  refine Real.le_sqrt_of_sq_le ?_
  norm_num

theorem solution :
    HalfFullBoundedEq := by
  intro N f ρ hbal hbdd hρ_pos hρ_lt
  rcases le_or_gt |ρ| (9 / 10) with h | h
  · exact SymQStab.Half.lowMidBoundedEq N f ρ hbal hbdd hρ_pos (le_trans h nine_tenths_le_R_old)
  · exact SymQStab.Half.highRhoBoundedEq N f ρ hbal hbdd (le_of_lt h) hρ_lt
