-- Prove2me | solution 1 for Erdos274.exactCovering_sum_inv_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:07.835143+00:00
-- url     : https://prove2.me/submissions/07c2a686-1a2b-4546-ba2c-180e5f1c3da4

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_0e.hex_c1.Thm_Erdos274_exactCovering_sum_inv_index_of_finite
public import Theorems.hex_64.hex_10.Thm_Erdos274_Group_ExactCovering_finiteQuotientCover_part_index
public import Theorems.hex_b9.hex_9a.Thm_Erdos274_Group_ExactCovering_finite_commonCore_quotient


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
namespace Erdos274
theorem _root_.solution {G : Type u} [Group G]
    {i : Type v} [Fintype i] (P : Group.ExactCovering G i) :
    ∑ j, ((P.parts j).index : ℚ)⁻¹ = 1 := by
  let : Finite (G ⧸ P.commonCore) := P.finite_commonCore_quotient
  simpa only [P.finiteQuotientCover_part_index] using
    exactCovering_sum_inv_index_of_finite P.finiteQuotientCover
end Erdos274
