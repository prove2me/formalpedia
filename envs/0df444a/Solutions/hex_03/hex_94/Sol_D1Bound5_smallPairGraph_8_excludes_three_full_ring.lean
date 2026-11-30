-- Prove2me | solution 1 for D1Bound5.smallPairGraph_8_excludes_three_full_ring
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:33:56.066502+00:00
-- url     : https://prove2.me/submissions/61b42394-42a5-439a-94dc-b1531d5c4338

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
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a3.hex_06.Def_D1Bound5_PairSeedDisks_Definitions
import Definitions.hex_31.hex_0e.Def_D1Bound5_SmallPairGraphCheck_Definitions
import Definitions.hex_88.hex_36.Def_D1Bound5_SmallPairGraphInputs8_Definitions_001
import Definitions.hex_2d.hex_59.Def_D1Bound5_SmallPairGraphInputs8_Definitions_002
import Definitions.hex_0a.hex_95.Def_D1Bound5_SmallPairGraphInputs8_Definitions_003
import Definitions.hex_f6.hex_93.Def_D1Bound5_SmallPairGraphInputs8_Definitions_004
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions
import Definitions.hex_23.hex_fb.Def_D1Bound5_SquareTest_Definitions
import Theorems.hex_28.hex_7c.Thm_D1Bound5_PairLightPrepared8_left_checked
import Theorems.hex_0c.hex_f1.Thm_D1Bound5_PairLightPrepared8_right_checked
import Theorems.hex_9c.hex_06.Thm_D1Bound5_QuadInt_hasSquareRoot_iff
import Theorems.hex_49.hex_a5.Thm_D1Bound5_pairGraphTriangleFreeBool_of_split
import Theorems.hex_ff.hex_84.Thm_D1Bound5_seedRootDisk_0_1_eq
import Theorems.hex_4b.hex_f5.Thm_D1Bound5_smallPairClosure_8_checked
import Theorems.hex_16.hex_8d.Thm_D1Bound5_smallPairFilter_8_checked
import Theorems.hex_21.hex_9c.Thm_D1Bound5_smallPairSeeds_8_checked
import Theorems.hex_41.hex_9c.Thm_D1Bound5_smallPairSieve_0_1_valid
import Theorems.hex_3d.hex_5c.Thm_D1Bound5_small_pair_graph_excludes_three_full_ring

section
namespace D1Bound5
set_option maxRecDepth 100000

theorem smallPairNoTriangle_8_checked :
    pairGraphTriangleFreeBool smallPairSieve_0_1 smallPairLarge_8 = true :=
  pairGraphTriangleFreeBool_of_split smallPairSieve_0_1 smallPairLarge_8 PairGraphPrepared8.colors
    PairLightPrepared8.left_checked PairLightPrepared8.right_checked

end D1Bound5
end
section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt

/-- Complete large-extension triangle exclusion for pair-table row 8. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 0 1 ≃+* 𝓞 K) (t : Fin 3 → QuadInt 0 1)
    (ht : IsD1Tuple t)
    (hpair : ∀ i, PairExtension smallPairA_8 smallPairB_8 (t i))
    (hlarge : ∀ i, 9 ≤ (t i).norm) (hbound : ∀ i, (t i).norm ≤ 10^1100)
    (hneA : ∀ i, t i ≠ smallPairA_8) (hneB : ∀ i, t i ≠ smallPairB_8) : False := by
  have hpos : 0 < discriminant 0 1 := by decide
  have hroot : ∃ r0, r0*r0 = smallPairA_8*smallPairB_8+1 :=
    (hasSquareRoot_iff hpos _).1 (by decide +kernel)
  apply small_pair_graph_excludes_three_full_ring hK phi hpos e smallPairA_8 smallPairB_8
    (by decide) (by decide) (by decide) hroot (by decide) (by decide)
    (10^1100) seedRootDisk_0_1 smallPairClosure_8 smallPairLarge_8
    smallPairSieve_0_1 smallPairSieve_0_1_valid ?_
    smallPairSeeds_8_checked smallPairClosure_8_checked smallPairFilter_8_checked
    smallPairNoTriangle_8_checked t ht hpair hlarge hbound hneA hneB
  intro q hq
  rw [seedRootDisk_0_1_eq, List.mem_toFinset] at hq
  exact hq

end D1Bound5
end

