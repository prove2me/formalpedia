-- Prove2me | solution 1 for WeilConjectures.Etale.chart_contribution_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:53.753546+00:00
-- url     : https://prove2.me/submissions/f07a6874-ecd2-406f-8923-b8a335814b74

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_cf.hex_af.Def_WeilConjectures_Etale_O4e8shEqHeavy1
import Definitions.hex_6d.hex_cb.Def_WeilConjectures_Etale_O4e8shEqHeavy2
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_6b.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_chartForgetSupport_const
import Theorems.hex_83.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_chartSupportedH_eq_transfer
import Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chart_contribution_transfer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

theorem shriekIdIso_hom_counit (X : Scheme.{0}) (B : SmallEtaleAbelianSheaf X) :
    (shriekIdIso X).hom.app B =
      (shriek (𝟙 X)).map ((restrIdIso X).inv.app B) ≫ (shriekAdj (𝟙 X)).counit.app B := by
  let A := shriekAdj (𝟙 X)
  let C := Adjunction.id.ofNatIsoRight (restrIdIso X).symm
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app A C B
  have hC : C.unit.app B = (restrIdIso X).inv.app B := by
    exact (TraceFormula.Glue.unit_ofNatIsoRight_app Adjunction.id (restrIdIso X).symm B).trans
      (Category.id_comp _)
  rw [hC] at h
  exact ((A.homEquiv B B).symm_apply_apply _).symm.trans
    ((congrArg (A.homEquiv B B).symm h).trans (A.homEquiv_counit B B _))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.Etale.TraceFlat (shriekIdIso_hom_counit)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem etaleAug_id (X : Scheme.{0}) (A : Ab.{1}) :
    etaleAug (𝟙 X) A = (shriekIdIso X).hom.app (const X A) := by
  have h : constIso (𝟙 X) A = (smallEtalePullbackId X).app (const X A) := by
    ext1
    rw [constIso, smallEtalePullbackConstantIso_id]
    simp
  rw [shriekIdIso_hom_counit, etaleAug, h]
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.FinPush

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

theorem chartHFinite_symm_map {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {F G : SmallEtaleAbelianSheaf X} (a : F ⟶ G) (m : ℕ) (z : F.H m) :
    (HFiniteEquiv f G m).symm (Sheaf.H.map a m z) =
      Sheaf.H.map ((smallEtalePushforward f).map a) m ((HFiniteEquiv f F m).symm z) := by
  let P := smallEtalePushforward f
  let w := (HFiniteEquiv f F m).symm z
  apply (HFiniteEquiv f G m).injective
  rw [AddEquiv.apply_symm_apply]
  change z.comp (Ext.mk₀ a) (add_zero m) = HFinite f G m
    (w.comp (Ext.mk₀ (P.map a)) (add_zero m))
  rw [← Ext.mapExactFunctor_mk₀]
  exact ((HFinite_comp f w (Ext.mk₀ a) (add_zero m)).trans
    (congrArg (fun b ↦ b.comp (Ext.mk₀ a) (add_zero m))
      (AddEquiv.apply_symm_apply (HFiniteEquiv f F m) z))).symm

variable {k : Type}
  [Field k]
  [IsAlgClosed k]
  {X Y : Scheme.{0}}
  [IsIntegral X]
  [IsIntegral Y]
  (f : X ⟶ Y)
  [IsFinite f]
  [Flat f]
  [LocallyOfFinitePresentation f]
  [IsDominant f]
  [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k))
  [IsProper cX]
  [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k))
  [IsProper cY]
  [SmoothOfRelativeDimension 1 cY]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.CurveTrace.Nonreduced (chartCoeff)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_unit_etaleAug {Y Q : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (B : Ab.{1}) :
    (shriekAdj k).unit.app (const Y B) ≫ (restrIsoPullback k).hom.app ((shriek k).obj (const Y B)) ≫
        (smallEtalePullback k).map (etaleAug k B) = (constIso k B).inv := by
  unfold etaleAug
  simp only [Functor.map_comp]
  rw [← (restrIsoPullback k).hom.naturality_assoc, ← (restrIsoPullback k).hom.naturality]
  refine ((shriekAdj k).unit_naturality_assoc _ _).trans ?_
  refine (congrArg (fun φ ↦ ((restrIsoPullback k).app (const Q B) ≪≫ constIso k B).inv ≫ φ)
    ((shriekAdj k).right_triangle_components_assoc _ _)).trans ?_
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_coeff_core {X A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι] (g : X ⟶ P)
    (hg : u ≫ ι = g) (B : Ab.{1}) :
    ((constIso u B).inv ≫
      (smallEtalePullback u).map ((shriekAdj ι).unit.app (const A B) ≫
        (restrIsoPullback ι).hom.app ((shriek ι).obj (const A B))) ≫
      (smallEtalePullbackComp u ι).inv.app ((shriek ι).obj (const A B)) ≫
      eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj ((shriek ι).obj (const A B))) hg)) ≫
      (smallEtalePullback g).map (etaleAug ι B) = (constIso g B).inv := by
  subst hg
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rw [← (smallEtalePullbackComp u ι).inv.naturality, Functor.comp_map, ← Functor.map_comp_assoc,
    Category.assoc, o4e8_unit_etaleAug, ← reassoc_of% (constIso_comp_inv ι u B), Iso.hom_inv_id_app,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_chartCoeff_etaleAug {X Γ A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι]
    (j : X ⟶ Γ) (p : Γ ⟶ P) (h : j ≫ p = u ≫ ι) (B : Ab.{1}) :
    chartCoeff u ι j p h B ≫ (smallEtalePullback (j ≫ p)).map (etaleAug ι B) = (constIso (j ≫ p) B).inv :=
  o4e8_coeff_core u ι (j ≫ p) h.symm B

private theorem o4e8_shEq_aug {U X : Scheme.{0}} {j j' : U ⟶ X} [Etale j] [Etale j'] (h : j = j') (A : Ab.{1}) :
    (o4e8shEq h).hom.app (const U A) ≫ etaleAug j' A = etaleAug j A := by
  subst h
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_sheafId {X W' : Scheme.{0}} (ι' : W' ⟶ X) [IsOpenImmersion ι'] (A : Ab.{1})
    {j' : W' ⟶ X} [IsOpenImmersion j'] (h : ι' ≫ 𝟙 X = j') :
    (shriek (𝟙 X)).map (genTransition (𝟙 X) ι' A) ≫ (shriek (𝟙 X)).map ((shriekIdIso X).hom.app (const X A)) ≫
        (shriekIdIso X).hom.app (const X A) =
      (shriekIdIso X).hom.app ((shriek (ι' ≫ 𝟙 X)).obj (const W' A)) ≫ (o4e8shEq h).hom.app (const W' A) ≫
        etaleAug j' A := by
  have h1 : genTransition (𝟙 X) ι' A ≫ (shriekIdIso X).hom.app (const X A) = etaleAug (ι' ≫ 𝟙 X) A := by
    rw [← etaleAug_id]
    exact etaleAug_comp ι' (𝟙 X) A
  rw [o4e8_shEq_aug, ← Functor.map_comp_assoc, h1]
  exact (shriekIdIso X).hom.naturality (etaleAug (ι' ≫ 𝟙 X) A)

/-- Transfer and restriction of a chart contribution -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} (d : ℕ)
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    (hsq : (𝟙 W' ≫ ι') ≫ f = (𝟙 W' ≫ b) ≫ ι) {Z : AddCommGrpCat.{1}}
    (h : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶ Z) :
    (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) ι' (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫ o4e8φ ℓ X f d ν ≫ h =
      o4e8ψ ℓ ι' d ν ≫ o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) d ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((smallEtalePushforward f).map ((shriek (𝟙 W' ≫ ι')).map
              (chartCoeff (𝟙 W' ≫ b) ι (𝟙 W' ≫ ι') f hsq (Lam.{0} ℓ ν))) ≫
            (supportedTrace (𝟙 W' ≫ ι') f).app ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ≫
            etaleAug ι (Lam.{0} ℓ ν)) ≫ h := by
  have hj : ι' ≫ 𝟙 X = 𝟙 W' ≫ ι' := by rw [Category.comp_id, Category.id_comp]
  have hY2 : (smallEtalePushforward f).map ((shriek (𝟙 W' ≫ ι')).map
        (chartCoeff (𝟙 W' ≫ b) ι (𝟙 W' ≫ ι') f hsq (Lam.{0} ℓ ν))) ≫
      (supportedTrace (𝟙 W' ≫ ι') f).app ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ≫
      etaleAug ι (Lam.{0} ℓ ν) =
      (smallEtalePushforward f).map ((shriek (𝟙 W' ≫ ι')).map (constIso ((𝟙 W' ≫ ι') ≫ f) (Lam.{0} ℓ ν)).inv) ≫
        (supportedTrace (𝟙 W' ≫ ι') f).app (const X (Lam.{0} ℓ ν)) := by
    rw [← o4e8_chartCoeff_etaleAug (𝟙 W' ≫ b) ι (𝟙 W' ≫ ι') f hsq (Lam.{0} ℓ ν), Functor.map_comp,
      Functor.map_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) ((supportedTrace (𝟙 W' ≫ ι') f).naturality (etaleAug ι (Lam.{0} ℓ ν))).symm
  have hN : ∀ {Z' : AddCommGrpCat.{1}} (k : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj
        ((smallEtalePushforward f).obj ((shriek (𝟙 W' ≫ ι')).obj
          ((smallEtalePullback ((𝟙 W' ≫ ι') ≫ f)).obj (const X (Lam.{0} ℓ ν))))) ⟶ Z'),
      o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) d ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((smallEtalePushforward f).map
          ((shriek (𝟙 W' ≫ ι')).map (constIso ((𝟙 W' ≫ ι') ≫ f) (Lam.{0} ℓ ν)).inv)) ≫ k =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((shriek (𝟙 W' ≫ ι')).map (constIso ((𝟙 W' ≫ ι') ≫ f) (Lam.{0} ℓ ν)).inv) ≫
        o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj
          ((smallEtalePullback ((𝟙 W' ≫ ι') ≫ f)).obj (const X (Lam.{0} ℓ ν)))) d ≫ k := by
    intro Z' k
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ k) ?_
    ext z
    exact (chartHFinite_symm_map f _ (2 * d) z).symm
  have hCS : ∀ {Z' : AddCommGrpCat.{1}}
      (k : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶ Z'),
      o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj
          ((smallEtalePullback ((𝟙 W' ≫ ι') ≫ f)).obj (const X (Lam.{0} ℓ ν)))) d ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((supportedTrace (𝟙 W' ≫ ι') f).app (const X (Lam.{0} ℓ ν))) ≫ k =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((forgetSupport (𝟙 W' ≫ ι') f).app (const X (Lam.{0} ℓ ν)) ≫ (constIso f (Lam.{0} ℓ ν)).hom) ≫
        o4e8φ ℓ X f d ν ≫ k := by
    intro Z' k
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ k) ?_
    ext z
    exact chartSupportedH_eq_transfer (𝟙 W' ≫ ι') f (Lam.{0} ℓ ν) (2 * d) z
  have hAug : (shriek (𝟙 W' ≫ ι')).map (constIso ((𝟙 W' ≫ ι') ≫ f) (Lam.{0} ℓ ν)).inv ≫
      (forgetSupport (𝟙 W' ≫ ι') f).app (const X (Lam.{0} ℓ ν)) ≫ (constIso f (Lam.{0} ℓ ν)).hom =
      etaleAug (𝟙 W' ≫ ι') (Lam.{0} ℓ ν) :=
    (chartForgetSupport_const (𝟙 W' ≫ ι') f (Lam.{0} ℓ ν)).trans rfl
  have hB : (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((shriek (𝟙 X)).map ((shriekIdIso X).hom.app (const X (Lam.{0} ℓ ν)))) ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((shriekIdIso X).hom.app (const X (Lam.{0} ℓ ν))) := by
    simp only [properLevelIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Functor.comp_map]
    exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
  rw [hY2, Functor.map_comp (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d))
    ((smallEtalePushforward f).map ((shriek (𝟙 W' ≫ ι')).map (constIso ((𝟙 W' ≫ ι') ≫ f) (Lam.{0} ℓ ν)).inv))
    ((supportedTrace (𝟙 W' ≫ ι') f).app (const X (Lam.{0} ℓ ν))),
    Category.assoc ((Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((smallEtalePushforward f).map
      ((shriek (𝟙 W' ≫ ι')).map (constIso ((𝟙 W' ≫ ι') ≫ f) (Lam.{0} ℓ ν)).inv))), hN, hCS, hB]
  rw [show (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) ι' (Lam.{0} ℓ ν)) =
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
      ((shriek (𝟙 X)).map (genTransition (𝟙 X) ι' (Lam.{0} ℓ ν))) from rfl]
  unfold o4e8ψ
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  refine congrArg (fun t => (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map t ≫
    o4e8φ ℓ X f d ν ≫ h) ?_
  rw [hAug, Functor.map_comp, Category.assoc]
  exact o4e8_sheafId ι' (Lam.{0} ℓ ν) hj

end WeilConjectures.Etale
end

end
