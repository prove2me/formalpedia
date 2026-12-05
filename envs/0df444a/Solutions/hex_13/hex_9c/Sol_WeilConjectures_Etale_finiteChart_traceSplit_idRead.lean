-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_traceSplit_idRead
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:39.195482+00:00
-- url     : https://prove2.me/submissions/5c4ac438-e40f-4b20-9d4f-c7b17350cfc3

import Mathlib
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_3b.hex_7a.Def_WeilConjectures_Etale_O4e8mtiotaHeavy2
import Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp
import Theorems.hex_51.hex_24.Thm_WeilConjectures_Etale_shriekCompIso_id_right

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_traceSplit_idRead`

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

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option Elab.async false

private theorem o4e8_shEq_app {U X : Scheme.{0}} {j j' : U ⟶ X} [Etale j] [Etale j'] (h : j = j')
    (A : SmallEtaleAbelianSheaf U) : (o4e8shEq h).hom.app A = eqToHom (by subst h; rfl) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_trCongr (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} {d : ℕ} (T : GeneratorTraces ℓ (𝟙 X) d)
    {V : Scheme.{0}} {a₁ a₂ : V ⟶ X} [Etale a₁] [Etale a₂] (h : a₁ = a₂) (ν : ℕ) :
    T.tr a₁ ν = (compactH (𝟙 X) (2 * d)).map ((o4e8shEq h).hom.app (const V (Lam.{0} ℓ ν))) ≫ T.tr a₂ ν := by
  subst h
  rw [show (o4e8shEq (rfl : a₁ = a₁)).hom.app (const V (Lam.{0} ℓ ν)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_mtlCongr (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W P : Scheme.{0}} {f₁ f₂ : W ⟶ Spec (.of K)} {j₁ j₂ : W ⟶ P} [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (hj : j₁ = j₂) (p : P ⟶ Spec (.of K)) [IsProper p] (fac₁ : j₁ ≫ p = f₁)
    (fac₂ : j₂ ≫ p = f₂) (hc : LocallyProjective K p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace W]
    (hu₁ : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f₁)
    (hu₂ : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f₂)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ) :
    o4e8mtl ℓ hℓ d ({ P := P, j := j₁, p := p, fac := fac₁ } : Model f₁) hc u hu₁ a ha ν =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).map
          ((o4e8shEq hj).hom.app (const W (Lam.{0} ℓ ν))) ≫
        o4e8mtl ℓ hℓ d ({ P := P, j := j₂, p := p, fac := fac₂ } : Model f₂) hc u hu₂ a ha ν := by
  subst hj
  obtain rfl : f₁ = f₂ := fac₁.symm.trans fac₂
  rw [show (o4e8shEq (rfl : j₁ = j₁)).hom.app (const W (Lam.{0} ℓ ν)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

private theorem o4e8_eqAux {C : Type*} [Category C] {X Y Z : C} (a : Z ⟶ X) (p : X = Y) (q : Y = X) :
    a = ((a ≫ eqToHom p) ≫ 𝟙 Y) ≫ eqToHom q := by
  subst p
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_idCoh {X' T : Scheme.{0}} (v : X' ⟶ T) [Etale v] (A : SmallEtaleAbelianSheaf X') :
    (shriekIdIso T).hom.app ((shriek (v ≫ 𝟙 T)).obj A) =
      (shriek (𝟙 T)).map ((o4e8shEq (Category.comp_id v)).hom.app A) ≫ (shriekCompIso v (𝟙 T)).inv.app A := by
  have hinv : (shriekCompIso v (𝟙 T)).inv =
      (Functor.whiskerLeft (shriek v) (shriekIdIso T).hom ≫ (Functor.rightUnitor (shriek v)).hom) ≫
        eqToHom (by simp only [Category.comp_id]) := by
    rw [← cancel_epi (shriekCompIso v (𝟙 T)).hom, Iso.hom_inv_id, ← Category.assoc, shriekCompIso_id_right,
      eqToHom_trans, eqToHom_refl]
  rw [hinv, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app, ← Category.assoc, ← Category.assoc, (shriekIdIso T).hom.naturality, o4e8_shEq_app]
  simp only [Functor.id_map]
  exact o4e8_eqAux (C := SmallEtaleAbelianSheaf T) _ _ _

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_cbt (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ) :
    haveI : TopologicalSpace.NoetherianSpace W := D.noeth
    chartBaseTrace ℓ hℓ d j p hp ι D ν =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).map
          ((shriekCompIso ι j).inv.app (const W (Lam.{0} ℓ ν))) ≫
        o4e8mtl ℓ hℓ d (canonicalModel j p ι) hp D.u D.hu D.a D.ha ν := rfl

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

set_option backward.isDefEq.respectTransparency.types false in

private lemma o4e8_K2a (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (T : GeneratorTraces ℓ (𝟙 X) d)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι) (ν : ℕ),
      T.tr ι ν = chartBaseTrace ℓ hℓ d (𝟙 X) g hproj ι D ν)
    {W : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g) (ν : ℕ) :
    haveI : TopologicalSpace.NoetherianSpace W := D.noeth
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map (etaleAug ι (Lam.{0} ℓ ν)) ≫
      (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν =
      o4e8mtl ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj D.u hu D.a D.ha ν := by
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  have t1 := T.transition (𝟙 X) ι ν
  have t4 : o4e8mtl ℓ hℓ d (canonicalModel (𝟙 X) g ι) hproj D.u D.hu D.a D.ha ν = _ :=
    o4e8_mtlCongr ℓ hℓ d (Category.comp_id ι) g (Category.assoc _ _ _) rfl hproj D.u D.hu hu D.a D.ha ν
  rw [o4e8_trCongr ℓ T (Category.comp_id ι) ν, hT ι D ν, o4e8_cbt, t4] at t1
  have sI := o4e8_sheafId ι (Lam.{0} ℓ ν) (Category.comp_id ι)
  have coh := o4e8_idCoh ι (const W (Lam.{0} ℓ ν))
  have hB : (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((shriek (𝟙 X)).map ((shriekIdIso X).hom.app (const X (Lam.{0} ℓ ν)))) ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((shriekIdIso X).hom.app (const X (Lam.{0} ℓ ν))) := by
    simp only [properLevelIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Functor.comp_map]
    exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
  haveI : IsIso ((shriekIdIso X).hom.app ((shriek (ι ≫ 𝟙 X)).obj (const W (Lam.{0} ℓ ν))) ≫
      (o4e8shEq (Category.comp_id ι)).hom.app (const W (Lam.{0} ℓ ν))) := inferInstance
  refine (cancel_epi ((Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
    ((shriekIdIso X).hom.app ((shriek (ι ≫ 𝟙 X)).obj (const W (Lam.{0} ℓ ν))) ≫
      (o4e8shEq (Category.comp_id ι)).hom.app (const W (Lam.{0} ℓ ν))))).mp ?_
  rw [← Functor.map_comp_assoc, Category.assoc, ← sI, Functor.map_comp, Functor.map_comp, ← hB,
    Category.assoc, Iso.hom_inv_id_app_assoc]
  refine (show (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) ι (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν = _ from
    t1).trans ?_
  rw [coh]
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace of a chart read through the identity -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (T : GeneratorTraces ℓ (𝟙 X) d)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι) (ν : ℕ),
      T.tr ι ν = chartBaseTrace ℓ hℓ d (𝟙 X) g hproj ι D ν) (ν : ℕ)
    {W : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map (etaleAug ι (Lam.{0} ℓ ν)) ≫
      (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν =
      o4e8mtι ℓ hℓ d g hproj ι D hu ν := by
  have hk := (o4e8_K2a ℓ hℓ g hproj d T hT ι D hu ν)
  exact hk

end WeilConjectures.Etale
end

end
