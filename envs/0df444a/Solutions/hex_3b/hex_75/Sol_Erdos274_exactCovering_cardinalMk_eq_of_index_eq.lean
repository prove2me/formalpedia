-- Prove2me | solution 1 for Erdos274.exactCovering_cardinalMk_eq_of_index_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:04.886867+00:00
-- url     : https://prove2.me/submissions/0078aa85-507d-4d7f-a4a5-13c93d48e480

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_bb.hex_f1.Thm_Erdos274_subgroup_cardinalMk_eq_iff_index_eq
public import Theorems.hex_64.hex_10.Thm_Erdos274_Group_ExactCovering_finiteQuotientCover_part_index
public import Theorems.hex_b9.hex_9a.Thm_Erdos274_Group_ExactCovering_finite_commonCore_quotient
public import Theorems.hex_77.hex_11.Thm_Erdos274_finiteQuotientCover_cardinalMk_eq_imp


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
namespace Erdos274
theorem _root_.solution {G : Type u} [Group G]
    {ι : Type v} [Fintype ι] (P : Group.ExactCovering G ι) (i j : ι)
    (h : (P.parts i).index = (P.parts j).index) :
    #(P.parts i) = #(P.parts j) := by
  let : Finite (G ⧸ P.commonCore) := P.finite_commonCore_quotient
  apply finiteQuotientCover_cardinalMk_eq_imp P i j
  apply (subgroup_cardinalMk_eq_iff_index_eq _ _).mpr
  simpa only [P.finiteQuotientCover_part_index] using h
end Erdos274
