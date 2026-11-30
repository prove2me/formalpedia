-- Prove2me | solution 1 for D1Bound5.PairLightPrepared8.left_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:36:29.258025+00:00
-- url     : https://prove2.me/submissions/a35eddd3-f50d-4ce9-aff8-9b660c66ca9e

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
import Definitions.hex_0a.hex_95.Def_D1Bound5_SmallPairGraphInputs8_Definitions_003
import Definitions.hex_f6.hex_93.Def_D1Bound5_SmallPairGraphInputs8_Definitions_004
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_87.hex_f6.Def_D1Bound5_SmallPairLightData8LeftRows_Definitions
import Definitions.hex_9b.hex_46.Def_D1Bound5_SmallPairLightData8LeftVertices_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions
import Definitions.hex_6a.hex_c7.Def_D1Bound5_SmallPairRawSelectedData8LeftCached_Definitions
import Definitions.hex_b5.hex_af.Def_D1Bound5_SmallPairRawSelectedData8LeftRows_Definitions
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Theorems.hex_d3.hex_a5.Thm_D1Bound5_PairLightAdaptivePrepared8_left_coverage_checked
import Theorems.hex_9d.hex_b7.Thm_D1Bound5_PairLightAdaptivePrepared8_left_signatures_checked
import Theorems.hex_c7.hex_21.Thm_D1Bound5_PairLightPrepared8_leftVertices_eq
import Theorems.hex_84.hex_11.Thm_D1Bound5_PairLightPrepared8_left_coverage_checked
import Theorems.hex_6b.hex_0c.Thm_D1Bound5_PairLightPrepared8_left_independent_checked
import Theorems.hex_d8.hex_60.Thm_D1Bound5_PairLightPrepared8_left_signatures_checked
import Theorems.hex_07.hex_68.Thm_D1Bound5_PairLightPrepared8_sieve_eq
import Theorems.hex_c1.hex_3f.Thm_D1Bound5_pairIndependentBool_of_light_selected_floor_certificate

section
namespace D1Bound5.PairLightPrepared8
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem left_certificate_checked :
    pairLightSelectedFloorIndependentCertificateBool 0 1 sieve
      leftVertices leftCached leftRows = true := by
  unfold pairLightSelectedFloorIndependentCertificateBool
  exact Bool.and_eq_true_iff.mpr ⟨left_coverage_checked,
    Bool.and_eq_true_iff.mpr ⟨left_signatures_checked, left_independent_checked⟩⟩

end D1Bound5.PairLightPrepared8
end

section
namespace D1Bound5.PairLightPrepared8
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem leftCached_eq :
    leftCached = PairSelectedPrepared8.leftCached.map pairLightCachedCoordinates := by
  rfl

theorem leftRows_eq : leftRows = PairSelectedPrepared8.leftRows := by
  rfl

theorem _root_.solution :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_8 PairGraphPrepared8.colors).1 = true := by
  apply pairIndependentBool_of_light_selected_floor_certificate (by decide) smallPairSieve_0_1
    (pairSplitByMask smallPairLarge_8 PairGraphPrepared8.colors).1 PairSelectedPrepared8.leftCached PairSelectedPrepared8.leftRows
  rw [← sieve_eq, ← leftVertices_eq, ← leftCached_eq, ← leftRows_eq]
  exact left_certificate_checked









end D1Bound5.PairLightPrepared8
end
