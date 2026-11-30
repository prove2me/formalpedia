-- Prove2me | solution 1 for D1Bound5.PairLightPrepared40.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:32:07.032283+00:00
-- url     : https://prove2.me/submissions/ae5676a6-8d6d-46e8-af9a-a23a270874ff

import Init
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_d9.hex_3b.Def_D1Bound5_PairCachedResidues_Definitions
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_4d.hex_cb.Def_D1Bound5_SmallPairGraphInputs40_Definitions_002
import Definitions.hex_08.hex_93.Def_D1Bound5_SmallPairLightData40_Definitions_001
import Definitions.hex_36.hex_6b.Def_D1Bound5_SmallPairLightData40_Definitions_003
import Definitions.hex_38.hex_6c.Def_D1Bound5_SmallPairLightData40_Definitions_004
import Definitions.hex_dd.hex_4c.Def_D1Bound5_SmallPairLightData40_Definitions_005
import Definitions.hex_6b.hex_fe.Def_D1Bound5_SmallPairRawSelectedData40_Definitions_003
import Definitions.hex_d0.hex_0b.Def_D1Bound5_SmallPairRawSelectedData40_Definitions_004
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_e8.hex_bf.Thm_D1Bound5_PairLightAdaptivePrepared40_right_coverage_checked
import Theorems.hex_e1.hex_38.Thm_D1Bound5_PairLightAdaptivePrepared40_right_signatures_checked
import Theorems.hex_25.hex_64.Thm_D1Bound5_PairLightPrepared40_rightVertices_eq
import Theorems.hex_ec.hex_69.Thm_D1Bound5_PairLightPrepared40_right_coverage_checked
import Theorems.hex_69.hex_05.Thm_D1Bound5_PairLightPrepared40_right_independent_checked
import Theorems.hex_86.hex_04.Thm_D1Bound5_PairLightPrepared40_right_signatures_checked
import Theorems.hex_b7.hex_d6.Thm_D1Bound5_PairLightPrepared40_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 2 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared40
end

section
namespace D1Bound5.PairLightPrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared40.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared40.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_2 (pairSplitByMask smallPairLarge_40 PairGraphPrepared40.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_2
    (pairSplitByMask smallPairLarge_40 PairGraphPrepared40.colors).2 PairSelectedPrepared40.rightCached PairSelectedPrepared40.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared40
end
