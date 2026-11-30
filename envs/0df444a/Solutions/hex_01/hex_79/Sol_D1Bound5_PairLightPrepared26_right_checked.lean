-- Prove2me | solution 1 for D1Bound5.PairLightPrepared26.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:18:14.743743+00:00
-- url     : https://prove2.me/submissions/1b82da16-1b8b-43c5-b0ba-001656f9c829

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
import Definitions.hex_bc.hex_d3.Def_D1Bound5_SmallPairGraphInputs26_Definitions_003
import Definitions.hex_49.hex_cc.Def_D1Bound5_SmallPairGraphInputs26_Definitions_004
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001
import Definitions.hex_a4.hex_f5.Def_D1Bound5_SmallPairLightData26_Definitions_008
import Definitions.hex_0a.hex_d9.Def_D1Bound5_SmallPairLightData26_Definitions_010
import Definitions.hex_13.hex_7e.Def_D1Bound5_SmallPairRawSelectedData26_Definitions_003
import Definitions.hex_b5.hex_92.Def_D1Bound5_SmallPairRawSelectedData26_Definitions_004
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Theorems.hex_ae.hex_48.Thm_D1Bound5_PairLightAdaptivePrepared26_right_coverage_checked
import Theorems.hex_21.hex_e4.Thm_D1Bound5_PairLightAdaptivePrepared26_right_signatures_checked
import Theorems.hex_06.hex_58.Thm_D1Bound5_PairLightPrepared26_rightVertices_eq
import Theorems.hex_f6.hex_5f.Thm_D1Bound5_PairLightPrepared26_right_coverage_checked
import Theorems.hex_46.hex_12.Thm_D1Bound5_PairLightPrepared26_right_independent_checked
import Theorems.hex_0e.hex_86.Thm_D1Bound5_PairLightPrepared26_right_signatures_checked
import Theorems.hex_0d.hex_50.Thm_D1Bound5_PairLightPrepared26_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared26
end

section
namespace D1Bound5.PairLightPrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared26.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared26.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_26 PairGraphPrepared26.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_1
    (pairSplitByMask smallPairLarge_26 PairGraphPrepared26.colors).2 PairSelectedPrepared26.rightCached PairSelectedPrepared26.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared26
end
