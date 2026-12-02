-- Prove2me | solution 1 for FiniteGraphFreeGroup.arborescence_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:00:09.314134+00:00
-- url     : https://prove2.me/submissions/538b6b38-530c-491c-9091-b66f91f87811

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
namespace FiniteGraphFreeGroup
theorem _root_.solution [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (T : WideSubquiver V) [Arborescence T] :
    Fintype.card (Quiver.Total T) = Fintype.card V - 1 := by
  classical
  letI : Fintype T := Fintype.ofEquiv V (Equiv.refl _)
  letI : Fintype {b : T // b ≠ root T} :=
    Fintype.subtype (Finset.univ.filter fun b => b ≠ root T) (by simp)
  rw [Fintype.card_congr (treeEdgeEquiv T)]
  rw [Fintype.card_subtype_compl]
  have hcard : Fintype.card T = Fintype.card V :=
    Fintype.card_congr (Equiv.refl V)
  rw [hcard]
  simp
end FiniteGraphFreeGroup
