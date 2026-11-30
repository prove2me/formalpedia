-- Prove2me | solution 1 for Erdos274.Chamber.eq_of_meet_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:10.804219+00:00
-- url     : https://prove2.me/submissions/f7db7edf-2e92-43d0-bbe6-1ea17c37b598

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_a2.hex_97.Thm_Erdos274_Chamber_exists_mul_of_coprime
public import Theorems.hex_2d.hex_88.Thm_Erdos274_Chamber_eq_of_meet_of_mul

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.Chamber
theorem _root_.solution {j k : κ} {δ : G ⧸ F} (hδj : δ ∈ shadow C F j)
    (hδk : δ ∈ shadow C F k) (hcop : Nat.Coprime (loc C F j) (loc C F k)) : j = k := by
  have hcop' : Nat.Coprime ((C.parts j ⊓ F).relIndex F) ((C.parts k ⊓ F).relIndex F) := by
    rwa [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right]
  exact eq_of_meet_of_mul C F hδj hδk fun f hf ↦
    exists_mul_of_coprime inf_le_right inf_le_right hcop' hf
end Erdos274.Chamber
