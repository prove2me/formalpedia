-- Prove2me | solution 1 for Erdos274.SevenCB.cb_loc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:21.655008+00:00
-- url     : https://prove2.me/submissions/93e4241d-1518-4796-bd49-bb07008edd36

module
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
public import Theorems.hex_73.hex_ca.Thm_Erdos274_CyclotomicBlock_cyclotomic_block_index


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenCB
open QuotientShadow SevenJoin Chamber CyclotomicBlock ExactEight
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]
namespace Erdos274.SevenCB
theorem _root_.solution [Finite G] [Group.IsSolvable G] {p : ℕ} [Fact p.Prime]
    (hres : IsPResidual p F) {j : κ} (hj : ¬ F ≤ C.parts j) (hpj : ¬ p ∣ loc C F j) :
    ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card G ∧ q ^ orderOf (q : ZMod p) ∣ loc C F j := by
  have hY : (C.parts j).subgroupOf F ≠ ⊤ := fun h ↦ hj (Subgroup.subgroupOf_eq_top.mp h)
  obtain ⟨q, hq, hqp, hqF, hdvd⟩ := cyclotomic_block_index hres hY hpj
  exact ⟨q, hq, hqp, hqF.trans (Subgroup.card_subgroup_dvd_card F), hdvd⟩
end Erdos274.SevenCB
