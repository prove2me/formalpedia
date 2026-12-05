-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_mapExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:43:05.167528+00:00
-- url     : https://prove2.me/submissions/d56f63e7-6fa8-4fb1-bfca-471a629e4d8e

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Definitions.hex_81.hex_bb.Def_WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.HFiniteEquiv_symm_mapExact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardFiniteHFiniteCocycleReadback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Cohomology along a finite map, by the exact pushforward -/
theorem _root_.solution
    {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    (F : SmallEtaleAbelianSheaf P) (n : ℕ) (x : F.H n) :
    (HFiniteEquiv p F n).symm x =
      (Ext.mk₀ (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        (x.mapExactFunctor (smallEtalePushforward p)) (zero_add n) := by
  let Z : Ab.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  let adj := smallEtalePullbackPushforwardAdjunction p
  let e := constIso p Z
  let β := betaConst p Z
  have hβ : (adj.homEquiv (const Q Z) (const P Z)).symm β = e.hom := by
    exact (adj.homEquiv (const Q Z) (const P Z)).symm_apply_apply e.hom
  have h₀ : HFinite p (const P Z) 0 (Ext.mk₀ β) = Ext.mk₀ (𝟙 (const P Z)) := by
    change (Ext.mk₀ e.inv).comp
      (extAdj adj (const Q Z) (const P Z) 0 (Ext.mk₀ β)) (zero_add 0) = _
    rw [extAdj_mk₀, hβ, Ext.mk₀_comp_mk₀, e.inv_hom_id]
  apply (HFiniteEquiv p F n).injective
  rw [AddEquiv.apply_symm_apply]
  symm
  change HFinite p F n
    ((Ext.mk₀ β).comp (x.mapExactFunctor (smallEtalePushforward p)) (zero_add n)) = x
  rw [FinPush.HFinite_comp, h₀, Ext.mk₀_id_comp]

end WeilConjectures.PoincareDuality.TraceFK
end

end
