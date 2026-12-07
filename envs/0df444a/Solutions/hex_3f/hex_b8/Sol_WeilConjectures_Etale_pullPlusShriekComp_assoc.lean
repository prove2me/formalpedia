-- Prove2me | solution 1 for WeilConjectures.Etale.pullPlusShriekComp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:40.760096+00:00
-- url     : https://prove2.me/submissions/a4655197-8c52-466d-9c5f-c6d6667f501c

import Mathlib
import Definitions.hex_2e.hex_79.Def_WeilConjectures_Etale_PullPlusShriekCompAssocDefs
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_14.hex_5e.Thm_WeilConjectures_Etale_L2ru1_restrCompPlusIso_eq_pullPlusRestrComp
import Theorems.hex_62.hex_73.Thm_WeilConjectures_Etale_openShriekUnit_comp

attribute [local instance] WeilConjectures.Etale.l2ruShriekLimits WeilConjectures.Etale.sq1fShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullPlusShriekComp_assoc`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

private theorem natTrans_ext_of_unit {C D : Type*} [Category* C] [Category* D] {L₁ : C ⥤ D}
    {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) {β β' : R₁ ⟶ R₂}
    (h : ∀ c, adj₁.unit.app c ≫ β.app (L₁.obj c) = adj₁.unit.app c ≫ β'.app (L₁.obj c)) : β = β' := by
  ext d
  have e1 : R₁.map (adj₁.counit.app d) ≫ β.app d =
      β.app (L₁.obj (R₁.obj d)) ≫ R₂.map (adj₁.counit.app d) := β.naturality _
  have e2 : R₁.map (adj₁.counit.app d) ≫ β'.app d =
      β'.app (L₁.obj (R₁.obj d)) ≫ R₂.map (adj₁.counit.app d) := β'.naturality _
  calc β.app d = (adj₁.unit.app (R₁.obj d) ≫ R₁.map (adj₁.counit.app d)) ≫ β.app d := by simp
    _ = (adj₁.unit.app (R₁.obj d) ≫ β.app (L₁.obj (R₁.obj d))) ≫ R₂.map (adj₁.counit.app d) := by
        rw [Category.assoc, e1, Category.assoc]
    _ = (adj₁.unit.app (R₁.obj d) ≫ β'.app (L₁.obj (R₁.obj d))) ≫ R₂.map (adj₁.counit.app d) := by
        rw [h]
    _ = β'.app d := by
        rw [Category.assoc, ← e2, ← Category.assoc]; simp

private theorem restrCompPlusIso_eq_lACI {Y'' Y' Y : Scheme.{0}} (b : Y'' ⟶ Y') (a : Y' ⟶ Y)
    [Etale b] [Etale a] :
    restrCompPlusIso b a = Adjunction.leftAdjointCompIso (restrDerivedAdj a) (restrDerivedAdj b)
      (restrDerivedAdj (b ≫ a)) (derivedPushCompositionNatIso b a).symm := rfl

private theorem pullPlusRestr_congr {U Z : Scheme.{0}} {h h' : U ⟶ Z} [Etale h] [Etale h'] (e : h = h') :
    pullPlus (restr h) = pullPlus (restr h') := by
  subst e; rfl

private theorem lACI_restr_congr {U W Z : Scheme.{0}} (a' : U ⟶ W) (c : W ⟶ Z) [Etale a'] [Etale c]
    {h h' : U ⟶ Z} [Etale h] [Etale h'] (e : h = h')
    (e' : derivedPush a' ⋙ derivedPush c ≅ derivedPush h) :
    Adjunction.leftAdjointCompIso (restrDerivedAdj c) (restrDerivedAdj a') (restrDerivedAdj h')
        (e' ≪≫ eqToIso (congrArg (fun m ↦ derivedPush m) e)) =
      Adjunction.leftAdjointCompIso (restrDerivedAdj c) (restrDerivedAdj a') (restrDerivedAdj h) e' ≪≫
        eqToIso (pullPlusRestr_congr e) := by
  subst e
  simp only [eqToIso_refl, Iso.trans_refl]

private theorem restrCompPlusIso_assoc {U V W Z : Scheme.{0}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] :
    Functor.isoWhiskerLeft (pullPlus (restr c)) (restrCompPlusIso a b) ≪≫ restrCompPlusIso (a ≫ b) c ≪≫
        eqToIso (pullPlusRestr_congr (Category.assoc a b c)) =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (restrCompPlusIso b c) (pullPlus (restr a)) ≪≫ restrCompPlusIso a (b ≫ c) := by
  have hc := DerivedPushCocycle.derivedPushCompositionNatIso_assoc a b c
  have hr : Functor.isoWhiskerLeft (derivedPush a) (derivedPushCompositionNatIso b c).symm ≪≫
      (derivedPushCompositionNatIso a (b ≫ c)).symm =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (derivedPushCompositionNatIso a b).symm (derivedPush c) ≪≫
          ((derivedPushCompositionNatIso (a ≫ b) c).symm ≪≫
            eqToIso (congrArg (fun m ↦ derivedPush m) (Category.assoc a b c))) := by
    apply Iso.ext
    rw [← Iso.inv_eq_inv]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      eqToIso.inv, Category.assoc]
    rw [hc]
    simp
  have key := Adjunction.leftAdjointCompIso_assoc (restrDerivedAdj c) (restrDerivedAdj b) (restrDerivedAdj a)
    (restrDerivedAdj (b ≫ c)) (restrDerivedAdj (a ≫ b)) (restrDerivedAdj (a ≫ (b ≫ c)))
    (derivedPushCompositionNatIso b c).symm (derivedPushCompositionNatIso a b).symm
    ((derivedPushCompositionNatIso (a ≫ b) c).symm ≪≫
      eqToIso (congrArg (fun m ↦ derivedPush m) (Category.assoc a b c)))
    (derivedPushCompositionNatIso a (b ≫ c)).symm hr
  rw [lACI_restr_congr (a ≫ b) c (Category.assoc a b c), ← restrCompPlusIso_eq_lACI,
    ← restrCompPlusIso_eq_lACI, ← restrCompPlusIso_eq_lACI, ← restrCompPlusIso_eq_lACI] at key
  exact key

private theorem pullPlusShriekComp_eq_lACI {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ X) [IsOpenImmersion k] :
    pPSC j k = (Adjunction.leftAdjointCompIso (oSA j) (oSA k) (oSA (j ≫ k))
      (pullPlusRestrComp j k).symm).symm := by
  apply Iso.ext
  apply (conjugateEquiv ((oSA j).comp (oSA k)) (oSA (j ≫ k))).injective
  rw [Iso.symm_hom, Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  apply natTrans_ext_of_unit ((oSA j).comp (oSA k))
  intro K
  rw [unit_conjugateEquiv, openShriekUnit_comp, Adjunction.comp_unit_app]
  simp only [Iso.symm_hom, Category.assoc]
  rfl

private theorem lACI_oSA {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ X) [IsOpenImmersion k] :
    Adjunction.leftAdjointCompIso (oSA j) (oSA k) (oSA (j ≫ k)) (pullPlusRestrComp j k).symm =
      (pPSC j k).symm := by
  rw [pullPlusShriekComp_eq_lACI, Iso.symm_symm_eq]

private theorem pullPlusRestr_congr' {U Z : Scheme.{0}} {h h' : U ⟶ Z} [IsOpenImmersion h]
    [IsOpenImmersion h'] (e : h = h') : pullPlus (restr h) = pullPlus (restr h') := by
  subst e; rfl

private theorem lACI_shriek_congr {U W Z : Scheme.{0}} (a' : U ⟶ W) (c : W ⟶ Z) [IsOpenImmersion a']
    [IsOpenImmersion c] {h h' : U ⟶ Z} [IsOpenImmersion h] [IsOpenImmersion h'] (e : h = h')
    (e' : pullPlus (restr c) ⋙ pullPlus (restr a') ≅ pullPlus (restr h)) :
    Adjunction.leftAdjointCompIso (oSA a') (oSA c) (oSA h') (e' ≪≫ eqToIso (pullPlusRestr_congr' e)) =
      Adjunction.leftAdjointCompIso (oSA a') (oSA c) (oSA h) e' ≪≫ eqToIso (pullPlus_shriek_congr e) := by
  subst e
  simp only [eqToIso_refl, Iso.trans_refl]

/-- Associativity of the composition isomorphisms of extensions by zero on $D^+$ -/
theorem _root_.solution {U V W Z : Scheme.{0}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (pPSC a (b ≫ c)).hom.app K ≫ (pPSC b c).hom.app ((pullPlus (shriek a)).obj K) =
      eqToHom (by rw [pullPlus_shriek_congr (Category.assoc a b c).symm]) ≫ (pPSC (a ≫ b) c).hom.app K ≫
        (pullPlus (shriek c)).map ((pPSC a b).hom.app K) := by
  have hR := restrCompPlusIso_assoc a b c
  rw [L2ru1.restrCompPlusIso_eq_pullPlusRestrComp, L2ru1.restrCompPlusIso_eq_pullPlusRestrComp,
    L2ru1.restrCompPlusIso_eq_pullPlusRestrComp, L2ru1.restrCompPlusIso_eq_pullPlusRestrComp] at hR
  have key := Adjunction.leftAdjointCompIso_assoc (oSA a) (oSA b) (oSA c) (oSA (a ≫ b)) (oSA (b ≫ c))
    (oSA (a ≫ (b ≫ c))) (pullPlusRestrComp a b).symm (pullPlusRestrComp b c).symm
    (pullPlusRestrComp a (b ≫ c)).symm
    ((pullPlusRestrComp (a ≫ b) c).symm ≪≫ eqToIso (pullPlusRestr_congr' (Category.assoc a b c))) hR
  rw [lACI_shriek_congr (a ≫ b) c (Category.assoc a b c), lACI_oSA, lACI_oSA, lACI_oSA, lACI_oSA] at key
  have := congrArg (fun α ↦ α.inv.app K) key
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, eqToIso.inv, Category.comp_id, Category.assoc,
    eqToHom_app] at this
  rw [this]

end WeilConjectures.Etale
end

end
