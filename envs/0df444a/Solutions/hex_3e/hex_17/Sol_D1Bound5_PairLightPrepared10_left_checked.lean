-- Prove2me | solution 1 for D1Bound5.PairLightPrepared10.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:32:09.998486+00:00
-- url     : https://prove2.me/submissions/a489522d-6e9e-4789-8c7c-df94846a7e28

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
import Definitions.hex_a5.hex_2b.Def_D1Bound5_SmallPairLightData10LeftCached_Definitions
import Definitions.hex_0d.hex_14.Def_D1Bound5_SmallPairLightData10LeftRows_Definitions
import Definitions.hex_23.hex_7c.Def_D1Bound5_SmallPairLightData10LeftVertices_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions
import Definitions.hex_5b.hex_76.Def_D1Bound5_SmallPairRawSelectedData10LeftCached_Definitions
import Definitions.hex_b1.hex_80.Def_D1Bound5_SmallPairRawSelectedData10LeftRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_f8.hex_61.Thm_D1Bound5_PairLightAdaptivePrepared10_left_coverage_checked
import Theorems.hex_12.hex_21.Thm_D1Bound5_PairLightAdaptivePrepared10_left_signatures_checked
import Theorems.hex_26.hex_25.Thm_D1Bound5_PairLightPrepared10_leftVertices_eq
import Theorems.hex_71.hex_e4.Thm_D1Bound5_PairLightPrepared10_left_coverage_checked
import Theorems.hex_b8.hex_b3.Thm_D1Bound5_PairLightPrepared10_left_independent_checked
import Theorems.hex_38.hex_50.Thm_D1Bound5_PairLightPrepared10_left_signatures_checked
import Theorems.hex_3d.hex_b3.Thm_D1Bound5_PairLightPrepared10_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared10
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared10
end

section
namespace D1Bound5.PairLightPrepared10
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared10.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared10.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_10 PairGraphPrepared10.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_10 PairGraphPrepared10.colors).1 PairSelectedPrepared10.leftCached PairSelectedPrepared10.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared10
end
