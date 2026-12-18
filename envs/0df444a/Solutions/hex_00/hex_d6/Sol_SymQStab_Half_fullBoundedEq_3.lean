-- Prove2me | solution 3 for SymQStab.Half.fullBoundedEq
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:28:53.96727+00:00
-- url     : https://prove2.me/submissions/fb8ecadd-ed1c-474a-947e-cf334dd24c8b

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_18.hex_b3.Def_SymQStabBridge
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

set_option autoImplicit false

theorem solution : HalfFullBoundedEq := by
  have h9 : (9 / 10 : ℝ) ≤ R_old := by
    unfold R_old
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  intro N f ρ hbal hbd h0 hlt1
  rcases le_or_gt (abs ρ) R_old with hle | hgt
  · have hold := QStab.halfOrderOld_both.2 N f ρ
        ((SymQStab.Bridge.isBalanced_iff f).mp hbal)
        ((SymQStab.Bridge.isBounded_iff f).mp hbd)
        h0
        (by simpa only [← SymQStab.Bridge.r_old_eq] using hle)
    constructor
    · intro hz
      have hz' : QStab.Spec.deficit ρ f = 0 := hz
      exact ((SymQStab.Bridge.isDictator_iff f).mpr (hold.mp hz'))
    · intro hd
      exact hold.mpr (((SymQStab.Bridge.isDictator_iff f).mp hd))
  · exact SymQStab.Half.highRhoBoundedEq N f ρ hbal hbd (le_trans h9 hgt.le) hlt1
