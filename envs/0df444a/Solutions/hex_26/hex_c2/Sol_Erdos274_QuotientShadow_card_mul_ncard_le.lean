-- Prove2me | solution 1 for Erdos274.QuotientShadow.card_mul_ncard_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:36.137296+00:00
-- url     : https://prove2.me/submissions/a92b8ced-b094-43d9-9ef7-b6841480e035

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_ac.hex_db.Thm_Erdos274_SevenJoin_card_mul_ncard_le_of_meet
public import Theorems.hex_67.hex_fb.Thm_Erdos274_SevenJoin_not_le_of_meet

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
namespace Erdos274.QuotientShadow
theorem _root_.solution (W : Finset ι) (hW : ∀ j ∈ W, ¬ F ≤ C.parts j)
    (Ω : Set (G ⧸ F)) (hΩ : ∀ δ ∈ Ω, ∃ j ∈ W, δ ∈ shadow C F j) :
    Nat.card F * Ω.ncard ≤ ∑ j ∈ nonUniv C F, Nat.card (C.parts j) := by
  classical
  apply SevenJoin.card_mul_ncard_le_of_meet C F Ω (nonUniv C F)
  intro k δ hδ hδk
  obtain ⟨j, hjW, hδj⟩ := hΩ δ hδ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    SevenJoin.not_le_of_meet C F (hW j hjW) hδj hδk⟩
end Erdos274.QuotientShadow
