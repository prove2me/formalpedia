-- Prove2me | solution 1 for D1Bound5.PairLightPrepared1.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:15:55.812673+00:00
-- url     : https://prove2.me/submissions/99390a60-3147-4518-a80a-817286b80c38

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
import Definitions.hex_b4.hex_4b.Def_D1Bound5_SmallPairGraphInputs1_Definitions_002
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_00.hex_67.Def_D1Bound5_SmallPairLightData1RightRows_Definitions
import Definitions.hex_8c.hex_5c.Def_D1Bound5_SmallPairLightData1Right_Definitions_001
import Definitions.hex_87.hex_a8.Def_D1Bound5_SmallPairLightData1Right_Definitions_002
import Definitions.hex_9f.hex_6a.Def_D1Bound5_SmallPairRawSelectedData1RightCached_Definitions
import Definitions.hex_24.hex_38.Def_D1Bound5_SmallPairRawSelectedData1RightRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_f8.hex_61.Thm_D1Bound5_PairLightAdaptivePrepared1_right_coverage_checked
import Theorems.hex_81.hex_8f.Thm_D1Bound5_PairLightAdaptivePrepared1_right_signatures_checked
import Theorems.hex_12.hex_22.Thm_D1Bound5_PairLightPrepared1_rightVertices_eq
import Theorems.hex_63.hex_b4.Thm_D1Bound5_PairLightPrepared1_right_coverage_checked
import Theorems.hex_34.hex_e6.Thm_D1Bound5_PairLightPrepared1_right_independent_checked
import Theorems.hex_44.hex_42.Thm_D1Bound5_PairLightPrepared1_right_signatures_checked
import Theorems.hex_4d.hex_19.Thm_D1Bound5_PairLightPrepared1_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared1
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared1
end

section
namespace D1Bound5.PairLightPrepared1
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared1.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared1.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_1 PairGraphPrepared1.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_1 PairGraphPrepared1.colors).2 PairSelectedPrepared1.rightCached PairSelectedPrepared1.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared1
end
