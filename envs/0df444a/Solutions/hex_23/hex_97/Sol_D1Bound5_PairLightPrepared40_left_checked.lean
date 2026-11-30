-- Prove2me | solution 1 for D1Bound5.PairLightPrepared40.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:24:24.452735+00:00
-- url     : https://prove2.me/submissions/b2b9f939-a3e7-49a6-86ef-1eee6b4e715a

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
import Definitions.hex_48.hex_e4.Def_D1Bound5_SmallPairLightData40_Definitions_002
import Definitions.hex_36.hex_6b.Def_D1Bound5_SmallPairLightData40_Definitions_003
import Definitions.hex_f3.hex_82.Def_D1Bound5_SmallPairRawSelectedData40_Definitions_001
import Definitions.hex_35.hex_6b.Def_D1Bound5_SmallPairRawSelectedData40_Definitions_002
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Theorems.hex_9e.hex_53.Thm_D1Bound5_PairLightAdaptivePrepared40_left_coverage_checked
import Theorems.hex_ae.hex_06.Thm_D1Bound5_PairLightAdaptivePrepared40_left_signatures_checked
import Theorems.hex_db.hex_50.Thm_D1Bound5_PairLightPrepared40_leftVertices_eq
import Theorems.hex_60.hex_fd.Thm_D1Bound5_PairLightPrepared40_left_coverage_checked
import Theorems.hex_3a.hex_21.Thm_D1Bound5_PairLightPrepared40_left_independent_checked
import Theorems.hex_41.hex_78.Thm_D1Bound5_PairLightPrepared40_left_signatures_checked
import Theorems.hex_b7.hex_d6.Thm_D1Bound5_PairLightPrepared40_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 1 2 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared40
end

section
namespace D1Bound5.PairLightPrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared40.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared40.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_1_2 (pairSplitByMask smallPairLarge_40 PairGraphPrepared40.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_1_2
    (pairSplitByMask smallPairLarge_40 PairGraphPrepared40.colors).1 PairSelectedPrepared40.leftCached PairSelectedPrepared40.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared40
end
