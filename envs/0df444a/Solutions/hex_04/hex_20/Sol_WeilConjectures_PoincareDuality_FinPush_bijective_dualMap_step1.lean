-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FinPush.bijective_dualMap_step1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:03.175248+00:00
-- url     : https://prove2.me/submissions/693e6518-e3fe-4bba-a2ab-e6af9f0983f7

import Mathlib
import Definitions.hex_26.hex_4f.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy1
import Theorems.hex_b7.hex_f9.Thm_WeilConjectures_PoincareDuality_FinPush_hcPushEquiv_comp
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FinPush.bijective_dualMap_step1`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma dualMap_apply_apply (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r s : ℕ)
    (h : r + s = 2 * d) (y : Ext F (qSh ℓ (openCompl i).toScheme) s)
    (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r) :
    dualMap ℓ i d Tr F r s h y x = Tr (x.comp (y.mapExactFunctor (shriek (jCompl i))) h) := rfl

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.PoincareDuality.FinPush.shriek_pfl

section Ext

variable (ℓ : ℕ) [Fact ℓ.Prime] {U U' : Scheme.{0}} (π : U' ⟶ U) [Etale π] [IsFinite π]

lemma extPushEquiv_symm_apply (e : shriek π ≅ smallEtalePushforward π)
    (F : SmallEtaleAbelianSheaf U') (s : ℕ) (y : Ext F (qSh ℓ U') s) :
    (extPushEquiv ℓ π e F s).symm y =
      (y.mapExactFunctor (smallEtalePushforward π)).comp (Ext.mk₀ (epsQ ℓ π e)) (add_zero s) := by
  show extAdj (pushAdj π e) F (qSh ℓ U) s (y.comp (Ext.mk₀ (restrQIso ℓ π).inv) (add_zero s)) = _
  rw [extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

end Ext

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}}
  (j : U ⟶ X)
  [IsOpenImmersion j]
  (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)]
  (f : X'' ⟶ X)
  [IsFinite f]

end Natural

section Cup

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

theorem cup_extPush {F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)} {r s n : ℕ}
    (x : SmallEtaleCohomology X ((shriek (jCompl i)).obj
      ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F)) r)
    (y : Ext F (qSh ℓ (pullback (jCompl i) f)) s) (h : r + s = n) :
    x.comp (((extPushEquiv ℓ (pullback.fst (jCompl i) f) e F s).symm y).mapExactFunctor
        (shriek (jCompl i))) h =
      Sheaf.H.map ((shriek (jCompl i)).map (epsQ ℓ (pullback.fst (jCompl i) f) e)) n
        ((hcPushEquiv i f (qSh ℓ (pullback (jCompl i) f)) n).symm
          ((hcPushEquiv i f F r x).comp
            (y.mapExactFunctor (shriek (pullback.snd (jCompl i) f))) h)) := by
  rw [← hcPushEquiv_comp, AddEquiv.symm_apply_apply, extPushEquiv_symm_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Sheaf.H.map_apply,
    Ext.comp_assoc_of_third_deg_zero]

end Cup

section Open

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X)

lemma extOpenHom_apply (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (s : ℕ)
    (y : Ext F (qSh ℓ (pullback (jCompl i) f)) s) :
    extOpenHom ℓ i f F s y =
      (y.mapExactFunctor (Tφ i f)).comp (Ext.mk₀ ((Tφ i f).map (constIso (phiOpen i f).hom (qAb ℓ)).inv ≫
        (adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme))) (add_zero s) := by
  rw [extOpenHom, AddMonoidHom.comp_apply, ExtTors.postcomp_apply', extAdj_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

theorem cup_open {F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)} {r s n : ℕ}
    (x : SmallEtaleCohomology X'' ((shriek (pullback.snd (jCompl i) f)).obj F) r)
    (y : Ext F (qSh ℓ (pullback (jCompl i) f)) s) (h : r + s = n) :
    (hcOpenEquiv i f F r x).comp ((extOpenEquiv ℓ i f F s y).mapExactFunctor
        (shriek (jCompl (pullback.fst f i)))) h =
      Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((Tφ i f).map (constIso (phiOpen i f).hom (qAb ℓ)).inv ≫
        (adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme))) n
        (hcOpenEquiv i f (qSh ℓ (pullback (jCompl i) f)) n
          (x.comp (y.mapExactFunctor (shriek (pullback.snd (jCompl i) f))) h)) := by
  have hn := mapExactFunctor_natTrans _ _ (sigmaOpen i f).hom y
  rw [extOpenEquiv, AddEquiv.ofBijective_apply, extOpenHom_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← ExtMap.mapExactFunctor_comp_functor]
  simp only [hcOpenEquiv, hIso_apply, Sheaf.H.map_apply, Iso.app_hom]
  refine (Ext.comp_assoc_of_second_deg_zero x _ _ h).trans ?_
  refine (congrArg (fun t ↦ x.comp t h)
    (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add s)).symm).trans ?_
  rw [← hn]
  refine (congrArg (fun t ↦ x.comp t h)
    (Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero s))).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero x _ _ h).symm.trans ?_
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero n)).symm

end Open

section Step1

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

/-- Duality transported along a finite map -/
theorem _root_.solution (d : ℕ)
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (r s : ℕ) (h : r + s = 2 * d)
    (hF : Function.Bijective
      (dualMap ℓ (pullback.fst f i) d (trStep1 ℓ i f e (2 * d) Tr) ((Tφ i f).obj F) r s h)) :
    Function.Bijective
      (dualMap ℓ i d Tr ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F) r s h) := by
  let E := (extPushEquiv ℓ (pullback.fst (jCompl i) f) e F s).trans (extOpenEquiv ℓ i f F s)
  let Hx := (hcPushEquiv i f F r).trans (hcOpenEquiv i f F r)
  have key : ∀ y x, dualMap ℓ i d Tr _ r s h y x =
      dualMap ℓ (pullback.fst f i) d (trStep1 ℓ i f e (2 * d) Tr) _ r s h (E y) (Hx x) := by
    intro y x
    rw [dualMap_apply_apply, dualMap_apply_apply]
    simp only [E, Hx, AddEquiv.trans_apply]
    rw [cup_open, trStep1]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [show Sheaf.H.map ((shriek (jCompl (pullback.fst f i))).map ((Tφ i f).map (constIso (phiOpen i f).hom (qAb ℓ)).inv ≫
      (adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme))) (2 * d) =
        ⇑(hIso (asIso ((shriek (jCompl (pullback.fst f i))).map ((Tφ i f).map (constIso (phiOpen i f).hom (qAb ℓ)).inv ≫
      (adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme)))) (2 * d)) from rfl,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    conv_lhs => rw [← (extPushEquiv ℓ (pullback.fst (jCompl i) f) e F s).symm_apply_apply y]
    rw [cup_extPush]
  have hpre : Function.Bijective
      (fun φ : (SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj
          ((Tφ i f).obj F)) r →+ QlZl ℓ) ↦ φ.comp Hx.toAddMonoidHom) := by
    refine ⟨fun a b hab ↦ ?_, fun φ ↦ ⟨φ.comp Hx.symm.toAddMonoidHom, ?_⟩⟩
    · ext x
      have := congrArg (fun φ : _ →+ QlZl ℓ ↦ φ (Hx.symm x)) hab
      simpa using this
    · ext x
      simp
  have heq : ⇑(dualMap ℓ i d Tr ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F) r s h) =
      (fun φ ↦ φ.comp Hx.toAddMonoidHom) ∘
        ⇑(dualMap ℓ (pullback.fst f i) d (trStep1 ℓ i f e (2 * d) Tr) ((Tφ i f).obj F) r s h) ∘ E := by
    funext y
    ext x
    exact key y x
  rw [heq]
  exact hpre.comp (hF.comp E.bijective)

end Step1

end WeilConjectures.PoincareDuality.FinPush
end

end
