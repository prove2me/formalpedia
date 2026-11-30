-- Prove2me | solution 1 for Erdos274.subgroup_enatCard_eq_iff_index_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:32.062322+00:00
-- url     : https://prove2.me/submissions/99e4abb6-4c7f-47da-9d2b-caa451d4a443

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_f4.hex_b8.Thm_Erdos274_subgroup_natCard_eq_iff_index_eq
public import Theorems.hex_8f.hex_99.Thm_Erdos274_enatCard_eq_iff_natCard_eq


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution (H K : Subgroup G) :
    ENat.card H = ENat.card K ↔ H.index = K.index :=
  (enatCard_eq_iff_natCard_eq (α := H) (β := K)).trans
    (subgroup_natCard_eq_iff_index_eq H K)
end Erdos274
