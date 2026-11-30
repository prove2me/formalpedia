-- Prove2me | solution 1 for Erdos274.ncard_image_mk_smul_coset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:09.684178+00:00
-- url     : https://prove2.me/submissions/cacd08af-d71b-4448-9de7-e90127992d98

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Theorems.hex_d3.hex_45.Thm_Erdos274_ncard_smul_coset
public import Theorems.hex_b0.hex_2f.Thm_Erdos274_image_smul_coset

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution (K : Subgroup G) [K.Normal] (x : G)
    (L : Subgroup G) :
    ((QuotientGroup.mk '' (x • (L : Set G))) : Set (G ⧸ K)).ncard =
      Nat.card (L.map (QuotientGroup.mk' K)) := by
  rw [show (QuotientGroup.mk : G → G ⧸ K) = (QuotientGroup.mk' K : G →* G ⧸ K)
      from rfl,
    image_smul_coset (QuotientGroup.mk' K) x L, ncard_smul_coset]
end Erdos274
