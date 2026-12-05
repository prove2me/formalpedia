-- Prove2me | solution 1 for WeilConjectures.Etale.L2.lerayThroughOpenIso_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:05.00889+00:00
-- url     : https://prove2.me/submissions/3f805981-bb4f-4ae1-b2e6-fdc1b3f47fe2

import Mathlib
import Definitions.hex_e1.hex_00.Def_WeilConjectures_Etale_L2_LerayThroughOpenIsoDominatedDefs
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_f1.hex_b5.Thm_WeilConjectures_Etale_L2c_lerayOpenExchangeNatIso_cocycle_inner
import Theorems.hex_62.hex_12.Thm_WeilConjectures_Etale_lerayDominatedNatIso_hom_app
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app

attribute [local instance] WeilConjectures.Etale.L2.l2ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L2.lerayThroughOpenIso_dominated`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso derivedPushCompositionNatIso)
open WeilConjectures.Etale.DerivedPushCocycle (derivedPushCompositionNatIso_assoc)

namespace WeilConjectures.Etale.L2

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Naturality of the passage through an open subset along a proper dominating map -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T P T' P' Q Y S : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P) [IsOpenImmersion t]
    (s : T ⟶ Y) (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H : IsPullback t s b k) (q : Q ⟶ S)
    (ρ : P' ⟶ P) [IsProper ρ] (hρ : LocallyProjective K ρ)
    (ρT : T' ⟶ T) [IsProper ρT] (hρT : LocallyProjective K ρT)
    (t' : T' ⟶ P') [IsOpenImmersion t'] (v' : X ⟶ T') [IsOpenImmersion v']
    (Ht : IsPullback t' ρT ρ t) (Hv : IsPullback v' (𝟙 X) ρT v)
    (Hvt : IsPullback (v' ≫ t') (𝟙 X) ρ (v ≫ t)) (Hc : IsPullback t' (ρT ≫ s) (ρ ≫ b) k)
    (hρb : LocallyProjective K (ρ ≫ b))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (x : D) :
    (lerayThroughOpenIso t' (ρT ≫ s) (ρ ≫ b) hρb k Hc v' q E hE).hom.app x =
      eqToHom (by rw [Category.assoc]) ≫
        (lerayDominatedNatIso (v ≫ t) (b ≫ q) ρ hρ (v' ≫ t') Hvt E hE).hom.app x ≫
        (lerayThroughOpenIso t s b hb k H v q E hE).hom.app x ≫
        (lerayShriekAb k q).map ((lerayDominatedNatIso v s ρT hρT v' Hv E hE).inv.app x) := by
  have hdi : (lerayDominatedNatIso v s ρT hρT v' Hv E hE).inv.app x =
      (derivedPush s).map ((dominatedInnerIso v ρT hρT v' Hv E hE).inv.app x) ≫
        (derivedPushCompositionNatIso ρT s).inv.app ((pullPlus (shriek v')).obj (E.obj x)) := by
    rw [← cancel_epi ((lerayDominatedNatIso v s ρT hρT v' Hv E hE).hom.app x), Iso.hom_inv_id_app,
      lerayDominatedNatIso_hom_app]
    simp only [Category.assoc]
    erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app]
    rfl
  rw [lerayThroughOpenIso_hom_app, lerayThroughOpenIso_hom_app,
    L2c.lerayOpenExchangeNatIso_cocycle_inner v t s b hb k H ρ hρ ρT hρT t' v' Ht Hv Hvt Hc hρb E hE x,
    lerayDominatedNatIso_hom_app, hdi]
  have hc := congrArg (fun τ ↦ τ.app ((pullPlus (shriek (v' ≫ t'))).obj (E.obj x)))
    (derivedPushCompositionNatIso_assoc ρ b q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id, eqToHom_app] at hc
  have nb := (derivedPushCompositionNatIso b q).hom.naturality
    ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') Hvt E hE).hom.app x)
  simp only [Functor.comp_map] at nb
  have nb' : (derivedPush (b ≫ q)).map ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') Hvt E hE).hom.app x) ≫
      (derivedPushCompositionNatIso b q).hom.app ((pullPlus (shriek (v ≫ t))).obj (E.obj x)) =
      (derivedPushCompositionNatIso b q).hom.app
          ((derivedPush ρ).obj ((pullPlus (shriek (v' ≫ t'))).obj (E.obj x))) ≫
        (derivedPush q).map ((derivedPush b).map ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') Hvt E hE).hom.app x)) :=
    nb
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
  rw [reassoc_of% hc, reassoc_of% nb']
  rfl

end WeilConjectures.Etale.L2
end

end
