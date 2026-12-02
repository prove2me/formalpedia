-- Prove2me | Definitions.hex_38.hex_26.Def_GraphCoveringTheory_Deck
-- name    : GraphCoveringTheory_Deck
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:04:24.92626+00:00
-- url     : https://prove2.me/theorems/3826a62f-9281-58ca-b2be-b2fa51a0c460
-- title:
--   Deck
-- statement:
--   Definitions and structural lemmas for Deck, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/GraphCoveringTheory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Schreier index formula via finite covering graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/Deck.lean

import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Mathlib.CategoryTheory.Action.Concrete
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
namespace GraphCoveringTheory
abbrev SchreierAction (G : Type u) [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] : Action FintypeCat G :=
  Action.FintypeCat.ofMulAction G (FintypeCat.of (G ⧸ H))
abbrev SchreierDeckGroup (G : Type u) [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] : Type _ := CategoryTheory.Aut (SchreierAction G H)
noncomputable def quotientDeckEndHom (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] : G ⧸ H →* End (SchreierAction G H) :=
  QuotientGroup.lift H (Action.FintypeCat.toEndHom H) (by
    intro n hn
    change Action.FintypeCat.toEndHom H n = 𝟙 _
    exact Action.FintypeCat.toEndHom_trivial_of_mem (N := H) hn)
@[simp]
lemma quotientDeckEndHom_mk (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] (g h : G) :
    (quotientDeckEndHom G H (g : G ⧸ H)).hom ⟦h⟧ = ⟦h * g⁻¹⟧ := rfl
@[simp]
lemma quotientDeckEndHom_apply_one (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] (q : G ⧸ H) :
    (quotientDeckEndHom G H q).hom (1 : G ⧸ H) = q⁻¹ := by
  refine QuotientGroup.induction_on q ?_
  intro g
  change (quotientDeckEndHom G H (g : G ⧸ H)).hom ⟦(1 : G)⟧ = _
  rw [quotientDeckEndHom_mk]
  simp
  exact rfl
noncomputable def quotientDeckUnitsHom (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] : (G ⧸ H) →* (End (SchreierAction G H))ˣ where
  toFun q :=
    { val := quotientDeckEndHom G H q
      inv := quotientDeckEndHom G H q⁻¹
      val_inv := by
        rw [← (quotientDeckEndHom G H).map_mul]
        simp
      inv_val := by
        rw [← (quotientDeckEndHom G H).map_mul]
        simp }
  map_one' := by
    apply Units.ext
    simp
  map_mul' q r := by
    apply Units.ext
    simp
noncomputable def quotientDeckHom (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] : (G ⧸ H) →* SchreierDeckGroup G H :=
  (Aut.unitsEndEquivAut (SchreierAction G H)).toMonoidHom.comp
    (quotientDeckUnitsHom G H)
lemma quotientDeckHom_hom (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] (q : G ⧸ H) :
    (quotientDeckHom G H q).hom.hom = (quotientDeckEndHom G H q).hom := rfl
@[simp]
lemma quotientDeckHom_apply_one (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] (q : G ⧸ H) :
    (quotientDeckHom G H q).hom.hom (1 : G ⧸ H) = q⁻¹ := by
  rw [quotientDeckHom_hom]
  exact quotientDeckEndHom_apply_one G H q
lemma schreierActionHom_ext_of_one (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)]
    (f g : SchreierAction G H ⟶ SchreierAction G H)
    (h : f.hom (1 : G ⧸ H) = g.hom (1 : G ⧸ H)) : f = g := by
  apply Action.hom_ext
  apply FintypeCat.hom_ext
  intro x
  induction x using Quotient.inductionOn with | _ a =>
    change (ConcreteCategory.hom f.hom) (a : G ⧸ H) =
      (ConcreteCategory.hom g.hom) (a : G ⧸ H)
    have ha : (a : G ⧸ H) = (a : G) • (1 : G ⧸ H) := by
      change QuotientGroup.mk' H a = (QuotientGroup.mk' H a) * 1
      simp
    have hf := ConcreteCategory.congr_hom (f.comm a) (1 : G ⧸ H)
    have hg := ConcreteCategory.congr_hom (g.comm a) (1 : G ⧸ H)
    rw [ha]
    exact hf.trans ((congrArg (fun z : G ⧸ H => (a : G) • z) h).trans hg.symm)
lemma quotientDeckHom_injective (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] :
    Function.Injective (quotientDeckHom G H) := by
  intro q r h
  have h' := congrArg (fun d : SchreierDeckGroup G H => d.hom.hom (1 : G ⧸ H)) h
  dsimp [SchreierAction] at h'
  rw [quotientDeckHom_apply_one, quotientDeckHom_apply_one] at h'
  have h'' := congrArg
    (fun x : (SchreierAction G H).V.obj => (x : G ⧸ H)) h'
  have h''' : q⁻¹ = r⁻¹ := h''
  exact inv_inj.mp h'''
lemma quotientDeckHom_surjective (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] :
    Function.Surjective (quotientDeckHom G H) := by
  intro d
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H (d.hom.hom (1 : G ⧸ H))
  refine ⟨(g⁻¹ : G ⧸ H), ?_⟩
  apply Aut.ext
  apply schreierActionHom_ext_of_one G H
  change (quotientDeckEndHom G H (g⁻¹ : G ⧸ H)).hom (1 : G ⧸ H) =
    d.hom.hom (1 : G ⧸ H)
  have hg' : ((g : G ⧸ H) : (SchreierAction G H).V.obj) =
      d.hom.hom (1 : G ⧸ H) := by
    exact congrArg (fun x : G ⧸ H => (x : (SchreierAction G H).V.obj)) hg
  have hg'' : (((g⁻¹ : G ⧸ H)⁻¹ : G ⧸ H) : (SchreierAction G H).V.obj) =
      d.hom.hom (1 : G ⧸ H) := by
    simpa only [inv_inv] using hg'
  simpa only [inv_inv] using
    (quotientDeckEndHom_apply_one G H (g⁻¹ : G ⧸ H)).trans hg''
noncomputable def quotientDeckGroupEquiv (G : Type u) [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] :
    G ⧸ H ≃* SchreierDeckGroup G H :=
  MulEquiv.ofBijective (quotientDeckHom G H)
    ⟨quotientDeckHom_injective G H, quotientDeckHom_surjective G H⟩
noncomputable def finiteIndexQuotientDeckGroupEquiv (G : Type u) [Group G]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] :
    letI : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
    G ⧸ H ≃* SchreierDeckGroup G H := by
  letI : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  exact quotientDeckGroupEquiv G H
end GraphCoveringTheory


