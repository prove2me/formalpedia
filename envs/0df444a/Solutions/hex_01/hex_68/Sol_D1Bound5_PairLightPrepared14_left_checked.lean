-- Prove2me | solution 1 for D1Bound5.PairLightPrepared14.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:37:37.08557+00:00
-- url     : https://prove2.me/submissions/56fa9701-e088-4b39-b582-2921325362d1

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
import Definitions.hex_8e.hex_45.Def_D1Bound5_SmallPairGraphInputs14_Definitions_003
import Definitions.hex_27.hex_02.Def_D1Bound5_SmallPairGraphInputs14_Definitions_004
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_58.hex_a1.Def_D1Bound5_SmallPairLightData14LeftVertices_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
import Definitions.hex_7a.hex_34.Def_D1Bound5_SmallPairRawSelectedData14LeftCached_Definitions
import Definitions.hex_cf.hex_6d.Def_D1Bound5_SmallPairRawSelectedData14LeftRows_Definitions
import Definitions.hex_46.hex_9c.Def_D1Bound5_SmallPairSieve_0_2_Definitions
import Theorems.hex_68.hex_53.Thm_D1Bound5_PairLightAdaptivePrepared14_left_coverage_checked
import Theorems.hex_89.hex_26.Thm_D1Bound5_PairLightAdaptivePrepared14_left_signatures_checked
import Theorems.hex_b6.hex_df.Thm_D1Bound5_PairLightPrepared14_leftVertices_eq
import Theorems.hex_e1.hex_7e.Thm_D1Bound5_PairLightPrepared14_left_coverage_checked
import Theorems.hex_b3.hex_e6.Thm_D1Bound5_PairLightPrepared14_left_independent_checked
import Theorems.hex_c2.hex_90.Thm_D1Bound5_PairLightPrepared14_left_signatures_checked
import Theorems.hex_04.hex_88.Thm_D1Bound5_PairLightPrepared14_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 2 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared14
end

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared14.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared14.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_2 (pairSplitByMask smallPairLarge_14 PairGraphPrepared14.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_2
    (pairSplitByMask smallPairLarge_14 PairGraphPrepared14.colors).1 PairSelectedPrepared14.leftCached PairSelectedPrepared14.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared14
end
