-- Prove2me | solution 1 for D1Bound5.PairLightPrepared10.right_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:40:38.934263+00:00
-- url     : https://prove2.me/submissions/17411c80-0e7e-43f1-ae38-248de8281a72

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
import Definitions.hex_42.hex_9b.Def_D1Bound5_SmallPairGraphInputs10_Definitions_003
import Definitions.hex_78.hex_c8.Def_D1Bound5_SmallPairGraphInputs10_Definitions_004
import Definitions.hex_8a.hex_db.Def_D1Bound5_SmallPairLightData10RightCached_Definitions
import Definitions.hex_44.hex_3e.Def_D1Bound5_SmallPairLightData10RightRows_Definitions
import Definitions.hex_b6.hex_0a.Def_D1Bound5_SmallPairLightData10RightVertices_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions
import Definitions.hex_6b.hex_e9.Def_D1Bound5_SmallPairRawSelectedData10RightCached_Definitions
import Definitions.hex_c8.hex_e2.Def_D1Bound5_SmallPairRawSelectedData10RightRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_ee.hex_af.Thm_D1Bound5_PairLightAdaptivePrepared10_right_coverage_checked
import Theorems.hex_b1.hex_64.Thm_D1Bound5_PairLightAdaptivePrepared10_right_signatures_checked
import Theorems.hex_dc.hex_e9.Thm_D1Bound5_PairLightPrepared10_rightVertices_eq
import Theorems.hex_f9.hex_51.Thm_D1Bound5_PairLightPrepared10_right_coverage_checked
import Theorems.hex_ff.hex_db.Thm_D1Bound5_PairLightPrepared10_right_independent_checked
import Theorems.hex_7c.hex_64.Thm_D1Bound5_PairLightPrepared10_right_signatures_checked
import Theorems.hex_3d.hex_b3.Thm_D1Bound5_PairLightPrepared10_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared10
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem right_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      rightVertices rightCached rightRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨right_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨right_signatures_checked, right_independent_checked⟩⟩

end D1Bound5.PairLightPrepared10
end

section
namespace D1Bound5.PairLightPrepared10
set_option maxRecDepth 100000
set_option maxHeartbeats 0













theorem rightCached_eq :
    rightCached = PairSelectedPrepared10.rightCached.map pairLightCachedCoordinates := by
  rfl

theorem rightRows_eq : rightRows = PairSelectedPrepared10.rightRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_10 PairGraphPrepared10.colors).2 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_10 PairGraphPrepared10.colors).2 PairSelectedPrepared10.rightCached PairSelectedPrepared10.rightRows
  rw [← sieve_eq, ← rightVertices_eq, ← rightCached_eq, ← rightRows_eq]
  exact right_certificate_checked

end D1Bound5.PairLightPrepared10
end
