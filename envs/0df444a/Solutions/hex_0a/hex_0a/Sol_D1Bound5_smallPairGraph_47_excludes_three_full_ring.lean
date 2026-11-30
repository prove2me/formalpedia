-- Prove2me | solution 1 for D1Bound5.smallPairGraph_47_excludes_three_full_ring
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:33:32.521235+00:00
-- url     : https://prove2.me/submissions/b7840948-c1bd-40ae-9d58-8736889b20e8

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
import Definitions.hex_31.hex_0e.Def_D1Bound5_SmallPairGraphCheck_Definitions
import Definitions.hex_0f.hex_3d.Def_D1Bound5_SmallPairGraphInputs47_Definitions_001
import Definitions.hex_e2.hex_75.Def_D1Bound5_SmallPairGraphInputs47_Definitions_002
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions
import Definitions.hex_23.hex_fb.Def_D1Bound5_SquareTest_Definitions
import Definitions.hex_85.hex_72.Def_D1Bound5_TwoSmallSeedDisks_Definitions
import Theorems.hex_10.hex_4a.Thm_D1Bound5_PairLightPrepared47_left_checked
import Theorems.hex_8d.hex_93.Thm_D1Bound5_PairLightPrepared47_right_checked
import Theorems.hex_9c.hex_06.Thm_D1Bound5_QuadInt_hasSquareRoot_iff
import Theorems.hex_49.hex_a5.Thm_D1Bound5_pairGraphTriangleFreeBool_of_split
import Theorems.hex_62.hex_01.Thm_D1Bound5_seedRootDisk_1_6_eq
import Theorems.hex_16.hex_2f.Thm_D1Bound5_smallPairClosure_47_checked
import Theorems.hex_a3.hex_c2.Thm_D1Bound5_smallPairFilter_47_checked
import Theorems.hex_7c.hex_93.Thm_D1Bound5_smallPairSeeds_47_checked
import Theorems.hex_7b.hex_09.Thm_D1Bound5_smallPairSieve_1_6_valid
import Theorems.hex_3d.hex_5c.Thm_D1Bound5_small_pair_graph_excludes_three_full_ring

section
namespace D1Bound5
set_option maxRecDepth 100000

theorem smallPairNoTriangle_47_checked :
    pairGraphTriangleFreeBool smallPairSieve_1_6 smallPairLarge_47 = true :=
  pairGraphTriangleFreeBool_of_split smallPairSieve_1_6 smallPairLarge_47 PairGraphPrepared47.colors
    PairLightPrepared47.left_checked PairLightPrepared47.right_checked

end D1Bound5
end
section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt

/-- Complete large-extension triangle exclusion for pair-table row 47. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 1 6 ≃+* 𝓞 K) (t : Fin 3 → QuadInt 1 6)
    (ht : IsD1Tuple t)
    (hpair : ∀ i, PairExtension smallPairA_47 smallPairB_47 (t i))
    (hlarge : ∀ i, 9 ≤ (t i).norm) (hbound : ∀ i, (t i).norm ≤ 10^1100)
    (hneA : ∀ i, t i ≠ smallPairA_47) (hneB : ∀ i, t i ≠ smallPairB_47) : False := by
  have hpos : 0 < discriminant 1 6 := by decide
  have hroot : ∃ r0, r0*r0 = smallPairA_47*smallPairB_47+1 :=
    (hasSquareRoot_iff hpos _).1 (by decide +kernel)
  apply small_pair_graph_excludes_three_full_ring hK phi hpos e smallPairA_47 smallPairB_47
    (by decide) (by decide) (by decide) hroot (by decide) (by decide)
    (10^1100) seedRootDisk_1_6 smallPairClosure_47 smallPairLarge_47
    smallPairSieve_1_6 smallPairSieve_1_6_valid ?_
    smallPairSeeds_47_checked smallPairClosure_47_checked smallPairFilter_47_checked
    smallPairNoTriangle_47_checked t ht hpair hlarge hbound hneA hneB
  intro q hq
  rw [seedRootDisk_1_6_eq, List.mem_toFinset] at hq
  exact hq

end D1Bound5
end

