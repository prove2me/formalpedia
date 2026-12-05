-- Prove2me | Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:38.198841+00:00
-- url     : https://prove2.me/theorems/ee2f529e-3b3c-546a-b30e-4fb6bff3e565
-- title:
--   The canonical section under transitions
-- statement:
--   The transition sends the canonical section of $(\mathbb Z/N)_{a\circ b}$ to the restriction of that of $(\mathbb Z/N)_a$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_dd.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionMate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The canonical section under transitions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

variable {W V U : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b]

local notation "siteObj" => Scheme.Etale.mk

/-- The morphism of étale objects given by `b`. -/
abbrev genTransitionSiteArrow : siteObj (b ≫ a) ⟶ siteObj a :=
  MorphismProperty.Over.homMk b rfl trivial

set_option backward.isDefEq.respectTransparency.types false in
private theorem genTransition_unit_mate (A : Ab.{1}) :
    (shriekAdj (b ≫ a)).homEquiv _ _ (genTransition a b A) =
      (restrConstIso b A).inv ≫
        (restr b).map ((shriekAdj a).unit.app (const V A)) ≫
        (restrCompIso b a).inv.app ((shriek a).obj (const V A)) := by
  simpa only [Category.comp_id, Adjunction.homEquiv_id] using
    (genTransition_mate a b A (𝟙 ((shriek a).obj (const V A))))

/-- The morphism to the terminal étale object. -/
private abbrev termArrow : (etaleMap b).obj (termObj W) ⟶ termObj V :=
  (termIsTerminal V).from _

set_option backward.isDefEq.respectTransparency.types false in
private theorem termArrow_comp :
    (etaleMapCompIso b a).hom.app (termObj W) ≫ (etaleMap a).map (termArrow b) ≫
      (isoTop (siteObj a)).hom =
    (isoTop (siteObj (b ≫ a))).hom ≫ genTransitionSiteArrow a b := by
  apply MorphismProperty.Over.Hom.ext
  have h : (termArrow b).left = b := by
    have hh := (termArrow b).w
    change (termArrow b).left ≫ 𝟙 V = 𝟙 W ≫ b at hh
    exact (Category.comp_id _).symm.trans (hh.trans (Category.id_comp b))
  change 𝟙 W ≫ (termArrow b).left ≫ 𝟙 V = 𝟙 W ≫ b
  exact congrArg (𝟙 W ≫ ·) ((congrArg (· ≫ 𝟙 V) h).trans (Category.comp_id b))

set_option backward.isDefEq.respectTransparency.types false in
private theorem genTransition_eSec_at_term (N : ℕ) :
    (genTransition a b (zmodAb N)).hom.app
      (op ((etaleMap (b ≫ a)).obj (termObj W))) (eSec' (siteObj (b ≫ a)) N) =
    (genSheaf (siteObj a) N).obj.map
      ((isoTop (siteObj (b ≫ a))).hom ≫ genTransitionSiteArrow a b).op
      (eSec (siteObj a) N) := by
  let A := zmodAb N
  let T := termObj W
  let T' := (etaleMap b).obj T
  let G := (shriek a).obj (const V A)
  let η := (shriekAdj a).unit.app (const V A)
  let κ := (etaleMapCompIso b a).hom.app T
  have hη := NatTrans.naturality_apply η.hom (termArrow b).op (cst A (termObj V) (ULift.up 1))
  change η.hom.app (op T') ((const V A).obj.map (termArrow b).op
      (cst A (termObj V) (ULift.up 1))) =
    G.obj.map ((etaleMap a).map (termArrow b)).op (eSec' (siteObj a) N) at hη
  rw [cst_map] at hη
  refine (app_eSec' (V := siteObj (b ≫ a)) (N := N) (G := G)
    (genTransition a b A)).trans ?_
  let adj := constantSheafAdj (smallEtaleSiteTopology W) Ab.{1} (termIsTerminal W)
  change (adj.homEquiv A ((restr (b ≫ a)).obj G)
    ((shriekAdj (b ≫ a)).homEquiv _ _ (genTransition a b A))) (ULift.up 1) = _
  rw [Adjunction.homEquiv_unit adj]
  let ev (f : const W A ⟶ (restr (b ≫ a)).obj G) :=
    f.hom.app (op T) (cst A T (ULift.up 1))
  change ev ((shriekAdj (b ≫ a)).homEquiv _ _ (genTransition a b A)) = _
  refine (congrArg ev (genTransition_unit_mate a b A)).trans ?_
  change G.obj.map κ.op (η.hom.app (op T')
    ((restrConstIso b A).inv.hom.app (op T) (cst A T (ULift.up 1)))) = _
  rw [restrConstIso_inv_cst b A T, hη, eSec'_eq (V := siteObj a) (N := N)]
  let k₁ := (etaleMap a).map (termArrow b)
  let k₂ := (isoTop (siteObj a)).hom
  let x := eSec (siteObj a) N
  change G.obj.map κ.op (G.obj.map k₁.op (G.obj.map k₂.op x)) = _
  calc
    _ = G.obj.map κ.op (G.obj.map (k₁ ≫ k₂).op x) :=
      congrArg (G.obj.map κ.op) (FilteredColim.presheaf_map_comp_apply G.obj k₁ k₂ x).symm
    _ = G.obj.map (κ ≫ k₁ ≫ k₂).op x :=
      (FilteredColim.presheaf_map_comp_apply G.obj κ (k₁ ≫ k₂) x).symm
    _ = _ := congrArg (fun f ↦ G.obj.map f.op x) (termArrow_comp a b)

set_option backward.isDefEq.respectTransparency.types false in

theorem genTransition_eSec (N : ℕ) :
    (genTransition a b (zmodAb N)).hom.app (op (siteObj (b ≫ a))) (eSec (siteObj (b ≫ a)) N) =
      (genSheaf (siteObj a) N).obj.map (genTransitionSiteArrow a b).op (eSec (siteObj a) N) := by
  let G := genSheaf (siteObj a) N
  let e := isoTop (siteObj (b ≫ a))
  apply (ConcreteCategory.bijective_of_isIso (G.obj.map e.hom.op)).1
  exact (app_eSec'_eq (V := siteObj (b ≫ a)) (N := N) (G := G)
    (genTransition a b (zmodAb N))).symm.trans
    ((genTransition_eSec_at_term a b N).trans (by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]))

end WeilConjectures.PoincareDuality.TraceFK


