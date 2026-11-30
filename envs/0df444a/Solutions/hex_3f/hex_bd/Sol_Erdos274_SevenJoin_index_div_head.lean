-- Prove2me | solution 1 for Erdos274.SevenJoin.index_div_head
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:18.809876+00:00
-- url     : https://prove2.me/submissions/914361e5-78bd-4991-a2ba-49541ab15dec

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_bc.hex_8c.Thm_Erdos274_QuotientShadow_sz_dvd_index


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
variable [F.Normal]
namespace Erdos274.SevenJoin
theorem _root_.solution (j : κ) : F.index / head C F j = sz C F j :=
  Nat.div_div_self (sz_dvd_index C F j) F.index_ne_zero_of_finite
end Erdos274.SevenJoin
