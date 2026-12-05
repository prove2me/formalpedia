-- Prove2me | solution 1 for WeilConjectures.Etale.higherGlobalSection_zero_class0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:53.870745+00:00
-- url     : https://prove2.me/submissions/886c1e1b-17aa-4af7-afc3-70530c8b6dac

import Mathlib
import Definitions.hex_36.hex_38.Def_WeilConjectures_Etale_O4e8e0
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherGlobalSection_zero_class0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem o4e8z_hdiZero_toHigher {P S : Scheme.{0}} (f : P ⟶ S) (G : SmallEtaleAbelianSheaf P) :
    toHigherDirectImage f 0 G ≫ ((higherDirectImageZeroIso f).hom.app G).hom =
      (relHZeroIso (smallEtaleSiteTopology P) (smallEtaleBaseChange f)).hom.app G := by
  simp only [higherDirectImageZeroIso, toHigherDirectImage, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, asIso_hom,
    Category.id_comp]
  change toSheafify _ _ ≫ (sheafifyMap _ _ ≫ sheafifyMap _ _ ≫
    ((sheafificationAdjunction (smallEtaleSiteTopology S) Ab.{1}).counit.app _).hom) = _
  rw [sheafificationAdjunction_counit_app_val]
  erw [← toSheafify_naturality_assoc, ← toSheafify_naturality_assoc, toSheafify_sheafifyLift]
  erw [Category.comp_id]

private theorem o4e8z_hdiZero_apply {P S : Scheme.{0}} (f : P ⟶ S) (G : SmallEtaleAbelianSheaf P)
    (U : SmallEtaleSite S)
    (y : Ext (freeSheaf (smallEtaleSiteTopology P) ((smallEtaleBaseChange f).obj U)) G 0) :
    ((higherDirectImageZeroIso f).hom.app G).hom.app (op U) ((toHigherDirectImage f 0 G).app (op U) y) =
      extFreeZeroEquiv (smallEtaleSiteTopology P) ((smallEtaleBaseChange f).obj U) G y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (o4e8z_hdiZero_toHigher f G) (op U)) y
  exact h

/-- Reading degree-zero global sections in $H^0(f_*R)$ -/
theorem _root_.solution {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (φ : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ F) :
    let eT := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let e := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal P))
    let c := e.hom ≫ eT.hom ≫ φ ≫ R.ι.f 0
    let hc : c ≫ R.cocomplex.d 0 1 = 0 := by simp [c]
    (o4e8e0 f R).hom.hom.app (op (topEtale S))
      (higherGlobalSection f 0 (extPrecompIso eT F 0 (Ext.mk₀ φ))) =
    o4e8class0 (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R c hc := by
  intro eT e c hc
  let U := op (topEtale S)
  let g := e.hom ≫ eT.hom ≫ φ
  have hx : extPrecompIso e F 0 (extPrecompIso eT F 0 (Ext.mk₀ φ)) = Ext.mk₀ g := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ eT.hom).comp (Ext.mk₀ φ) (zero_add 0)) (zero_add 0) = _
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  have hsec : ((higherDirectImageZeroIso f).hom.app F).hom.app U
      (higherGlobalSection f 0 (extPrecompIso eT F 0 (Ext.mk₀ φ))) =
      homFreeSheafEquiv (smallEtaleSiteTopology P) ((smallEtaleBaseChange f).obj (topEtale S)) F g := by
    change ((higherDirectImageZeroIso f).hom.app F).hom.app U
      ((toHigherDirectImage f 0 F).app U (extPrecompIso e F 0 (extPrecompIso eT F 0 (Ext.mk₀ φ)))) = _
    rw [o4e8z_hdiZero_apply, hx]
    exact congrArg (homFreeSheafEquiv _ _ F) (Ext.homEquiv₀.apply_symm_apply g)
  have he0 : (o4e8e0 f R).hom = (higherDirectImageZeroIso f).hom.app F ≫
      R.toRightDerivedZero' (smallEtalePushforward f) ≫ (CochainComplex.isoHomologyπ₀ _).hom := by
    have h := R.toRightDerivedZero_eq (smallEtalePushforward f)
    change (higherDirectImageZeroIso f).hom.app F ≫ (smallEtalePushforward f).toRightDerivedZero.app F ≫
      (R.isoRightDerivedObj (smallEtalePushforward f) 0).hom = _
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcyc : (pushCx (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R).liftCycles
      (trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange f) (topEtale S) _ c) 1 (by simp)
      (o4e8_trFree_comp_d0 (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R hc) =
      trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange f) (topEtale S) _ g ≫
        R.toRightDerivedZero' (smallEtalePushforward f) := by
    rw [InjectiveResolution.toRightDerivedZero', HomologicalComplex.comp_liftCycles]
    congr 1
    change trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange f) (topEtale S) _ (g ≫ R.ι.f 0) = _
    exact trFree_comp (smallEtaleSiteTopology S) (smallEtaleBaseChange f) g (R.ι.f 0)
  unfold o4e8class0
  rw [homFreeSheafEquiv_comp, hcyc, homFreeSheafEquiv_comp, homFreeSheafEquiv_trFree, ← hsec, he0]
  rfl

end WeilConjectures.Etale
end

end
