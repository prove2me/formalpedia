-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenExchangeNatIso_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:29.327156+00:00
-- url     : https://prove2.me/submissions/7ca05b24-8b1a-429c-ac27-f093b19aeae2

import Mathlib
import Definitions.hex_50.hex_1c.Def_WeilConjectures_Etale_LerayOpenExchangeNatIsoCrossNatDefs
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy

attribute [local instance] WeilConjectures.Etale.bc5e10aShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenExchangeNatIso_crossNat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayOpenExchangeNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayOpenExchangeNatIso_hom_app {K : Type} [Field K] [PerfectField K]
    {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective K g)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayOpenExchangeNatIso jP r g hg jV H j E hE).hom.app x =
      (pullPlus (shriek jV)).map ((WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict jP r g jV H j).inv.app (E.obj x)) ≫
        (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jV).counit.app ((lerayShriekAb (j ≫ jP) g).obj (E.obj x)) := by
  simp only [lerayOpenExchangeNatIso, WeilConjectures.PoincareDuality.TraceFK.openShriekCounitNatIso,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, asIso_hom, Functor.rightUnitor_hom_app, Category.id_comp, Category.comp_id]
  erw [Category.comp_id]
  all_goals rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the open exchange isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective K g)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (E₁ : D₁ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE₁ : LerayLevelDiagram E₁)
    (E₂ : D₂ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE₂ : LerayLevelDiagram E₂)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (lerayOpenExchangeNatIso jP r g hg jV H j E₁ hE₁).hom.app x₁ ≫ (lerayShriekAb (j ≫ jP) g).map f =
      (lerayShriekAb j r ⋙ pullPlus (shriek jV)).map f ≫
        (lerayOpenExchangeNatIso jP r g hg jV H j E₂ hE₂).hom.app x₂ := by
  have nε := (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jV).counit_naturality
    ((lerayShriekAb (j ≫ jP) g).map f)
  have n2 := (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict jP r g jV H j).inv.naturality f
  rw [lerayOpenExchangeNatIso_hom_app, lerayOpenExchangeNatIso_hom_app, Category.assoc]
  erw [← nε, ← Functor.map_comp_assoc, ← n2, Functor.map_comp_assoc]
  all_goals rfl

end WeilConjectures.Etale
end

end
