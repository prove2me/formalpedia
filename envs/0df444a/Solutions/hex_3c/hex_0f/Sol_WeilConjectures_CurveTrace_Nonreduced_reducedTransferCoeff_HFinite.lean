-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_HFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:54.586548+00:00
-- url     : https://prove2.me/submissions/30f3b967-bb57-4e7b-bac9-327132ba7a31

import Mathlib
import Definitions.hex_18.hex_57.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeff
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_0a.hex_73.Thm_WeilConjectures_PoincareDuality_TraceFK_HFiniteEquiv_symm_mapExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_HFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

variable {X X' X'' Y Y' Y'' : Scheme.{0}}
  {f : Y ⟶ X}

section
variable {A B C : Scheme.{0}} (p : A ⟶ B) (q : B ⟶ C)

theorem unit_pullbackComp (c : SmallEtaleAbelianSheaf C) :
    (smallEtalePullbackPushforwardAdjunction q).unit.app c ≫
      (smallEtalePushforward q).map ((smallEtalePullbackPushforwardAdjunction p).unit.app
        ((smallEtalePullback q).obj c)) ≫
      (smallEtalePushforwardComp p q).hom.app _ =
    (smallEtalePullbackPushforwardAdjunction (p ≫ q)).unit.app c ≫
      (smallEtalePushforward (p ≫ q)).map ((smallEtalePullbackComp p q).hom.app c) := by
  have k := unit_conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
    (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
    (smallEtalePullbackComp p q).hom c
  have e : conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
      (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
      (smallEtalePullbackComp p q).hom = (smallEtalePushforwardComp p q).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [e, Adjunction.comp_unit_app, Category.assoc] at k
  exact k
end

end WeilConjectures.Etale
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem constIso_comp_inv (A : Ab.{1}) :
    (constIso f A).inv ≫ (smallEtalePullback f).map (constIso g A).inv =
      (constIso (f ≫ g) A).inv ≫ (smallEtalePullbackComp f g).hom.app (const Z A) := by
  exact (WeilConjectures.Etale.constIso_comp_inv g f A).symm

end WeilConjectures.CurveTrace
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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK (compactH HFiniteEquiv_symm_mapExact chartHFinite_symm_map)
open WeilConjectures.PoincareDuality.FinPush (mapExactFunctor_natTrans)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4h_betaConst_comp {X Y Z : Scheme.{0}} (g : X ⟶ Y) (f : Y ⟶ Z) (A : Ab.{1}) :
    betaConst (g ≫ f) A = betaConst f A ≫ (smallEtalePushforward f).map (betaConst g A) ≫
      (smallEtalePushforwardComp g f).hom.app _ := by
  have hc := WeilConjectures.CurveTrace.constIso_comp_inv g f A
  have hc' : (smallEtalePullbackComp g f).hom.app (const Z A) ≫
      (smallEtalePullback g).map (constIso f A).hom ≫ (constIso g A).hom = (constIso (g ≫ f) A).hom := by
    rw [← cancel_epi (constIso (g ≫ f) A).inv, ← reassoc_of% hc]
    simp
  have hu := unit_pullbackComp g f (const Z A)
  have hn := (smallEtalePushforwardComp g f).hom.naturality
    ((smallEtalePullback g).map (constIso f A).hom ≫ (constIso g A).hom)
  have hug := (smallEtalePullbackPushforwardAdjunction g).unit.naturality (constIso f A).hom
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hn hug
  simp only [betaConst, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [← hc', Functor.map_comp, ← reassoc_of% hu, ← hn, Functor.map_comp, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← reassoc_of% hug]
  simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4h_HFinite_comp {X Y Z : Scheme.{0}} (g : X ⟶ Y) (f : Y ⟶ Z) [IsFinite g] [IsFinite f]
    (B : SmallEtaleAbelianSheaf X) (n : ℕ) (y : B.H n) :
    (HFiniteEquiv (g ≫ f) B n).symm y =
      Sheaf.H.map ((smallEtalePushforwardComp g f).hom.app B) n
        ((HFiniteEquiv f _ n).symm ((HFiniteEquiv g B n).symm y)) := by
  rw [HFiniteEquiv_symm_mapExact, HFiniteEquiv_symm_mapExact, HFiniteEquiv_symm_mapExact, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← WeilConjectures.ExtMap.mapExactFunctor_comp_functor,
    Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePushforwardComp g f).hom y, Ext.mk₀_comp_mk₀_assoc,
    q4h_betaConst_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in
private theorem q4h_pullbackCoeff_unit {Q Q' : Scheme.{0}} (r : Q' ⟶ Q) [IsFinite r]
    (A : SmallEtaleAbelianSheaf Q) (n : ℕ) (z : A.H n) :
    pullbackCoeff r ((smallEtalePullbackPushforwardAdjunction r).unit.app A) n z =
      HFinite r ((smallEtalePullback r).obj A) n
        (Sheaf.H.map ((smallEtalePullbackPushforwardAdjunction r).unit.app A) n z) := by
  simp only [pullbackCoeff, HFinite, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.mk'_apply, WeilConjectures.Etale.extAdj_apply, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 3

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction to the reduced model on compactly supported $H^2$ read through finite pushforward -/
theorem _root_.solution {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    [IsFinite p] (F : SmallEtaleAbelianSheaf P)
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj F)) :
    (HFiniteEquiv (reductionInclusion Q ≫ p) _ 2).symm
        ((compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p F) (reductionRestrictionCoeff j _ z)) =
      Sheaf.H.map (reducedTransferCoeff j p F) 2 ((HFiniteEquiv p _ 2).symm z) := by
  let r := reductionInclusion Q
  let A := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)
  let c := (shriekCartesianIso j r (reducedSourceMap j) (reducedOpenMap j)
      (IsPullback.of_hasPullback j r)).hom.app ((smallEtalePullback (j ≫ p)).obj F) ≫
    (shriek (reducedOpenMap j)).map (reducedModelCoeff j p F)
  have h1 : (compactH (reducedOpenMap j) 2).map (reducedModelCoeff j p F) (reductionRestrictionCoeff j _ z) =
      HFinite r _ 2 (Sheaf.H.map ((smallEtalePullbackPushforwardAdjunction r).unit.app A ≫
        (smallEtalePushforward r).map c) 2 z) := by
    change Sheaf.H.map ((shriek (reducedOpenMap j)).map (reducedModelCoeff j p F)) 2
      (Sheaf.H.map ((shriekCartesianIso j r (reducedSourceMap j) (reducedOpenMap j)
        (IsPullback.of_hasPullback j r)).hom.app ((smallEtalePullback (j ≫ p)).obj F)) 2
        (pullbackCoeff r ((smallEtalePullbackPushforwardAdjunction r).unit.app A) 2 z)) = _
    have key := WeilConjectures.PoincareDuality.FinPush.HFinite_comp r
      (Sheaf.H.map ((smallEtalePullbackPushforwardAdjunction r).unit.app A) 2 z) (Ext.mk₀ c) (add_zero 2)
    rw [Ext.mapExactFunctor_mk₀] at key
    rw [← Sheaf.H.map_comp_apply, q4h_pullbackCoeff_unit,
      Sheaf.H.map_comp_apply ((smallEtalePullbackPushforwardAdjunction r).unit.app A)]
    exact key.symm
  rw [h1, q4h_HFinite_comp]
  have e3 : (HFiniteEquiv r _ 2).symm (HFinite r _ 2 (Sheaf.H.map
      ((smallEtalePullbackPushforwardAdjunction r).unit.app A ≫ (smallEtalePushforward r).map c) 2 z)) =
      Sheaf.H.map ((smallEtalePullbackPushforwardAdjunction r).unit.app A ≫
        (smallEtalePushforward r).map c) 2 z := (HFiniteEquiv r _ 2).symm_apply_apply _
  rw [e3, chartHFinite_symm_map, ← Sheaf.H.map_comp_apply]
  rfl

end WeilConjectures.CurveTrace.Nonreduced
end

end
