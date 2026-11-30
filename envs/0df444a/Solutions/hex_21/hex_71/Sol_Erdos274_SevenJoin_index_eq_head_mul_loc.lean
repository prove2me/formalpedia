-- Prove2me | solution 1 for Erdos274.SevenJoin.index_eq_head_mul_loc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:37.143146+00:00
-- url     : https://prove2.me/submissions/dc842f27-9bdf-437c-b472-dd19401324c0

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_6b.hex_de.Thm_Erdos274_SevenJoin_card_inf_mul_loc
public import Theorems.hex_8d.hex_2f.Thm_Erdos274_QuotientShadow_card_eq_mul_sz
public import Theorems.hex_bc.hex_8c.Thm_Erdos274_QuotientShadow_sz_dvd_index
public import Theorems.hex_4f.hex_bf.Thm_Erdos274_QuotientShadow_sz_pos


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
theorem _root_.solution (j : κ) : (C.parts j).index = head C F j * loc C F j := by
  have h1 := card_eq_mul_sz C F j
  have h2 := card_inf_mul_loc C F j
  have h3 := Subgroup.card_mul_index F
  have h4 := (C.parts j).card_mul_index
  have hs0 := sz_pos C F j
  have hI0 : 0 < Nat.card (C.parts j ⊓ F : Subgroup G) := Nat.card_pos
  obtain ⟨c, hc⟩ := sz_dvd_index C F j
  have hhead : head C F j = c := by rw [head, hc, Nat.mul_div_cancel_left _ hs0]
  rw [hhead]
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hI0 hs0) ?_
  calc Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j * (C.parts j).index
      = Nat.card (C.parts j) * (C.parts j).index := by rw [h1]
    _ = Nat.card F * F.index := by rw [h4, h3]
    _ = Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j * (c * loc C F j) := by
        rw [← h2, hc]; ring
end Erdos274.SevenJoin
