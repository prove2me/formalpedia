-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartFinite_bdry_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:47.088148+00:00
-- url     : https://prove2.me/submissions/530f98c2-5c42-4299-b35a-afe0a7e8ee86

import Mathlib
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartFinite_bdry_zero`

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

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality.FinPush

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

/-- Finite pushforward commutes with the first boundary map -/
theorem _root_.solution {S : ShortComplex (SmallEtaleAbelianSheaf X)}
    {T : ShortComplex (SmallEtaleAbelianSheaf Y)} (hs : S.ShortExact) (ht : T.ShortExact)
    (a : S.map (smallEtalePushforward f) ⟶ T) (z : S.X₃.H 0) :
    Sheaf.H.map a.τ₁ 1 ((HFiniteEquiv f S.X₁ 1).symm (bdry hs 0 z)) =
      bdry ht 0 (Sheaf.H.map a.τ₃ 0 ((HFiniteEquiv f S.X₃ 0).symm z)) := by
  let P := smallEtalePushforward f
  let sp := hs.map_of_exact P
  let w := (HFiniteEquiv f S.X₃ 0).symm z
  have hclass : sp.extClass = hs.extClass.mapExactFunctor P :=
    (Ext.mapExactFunctor_extClass P hs).symm
  have hw : (HFiniteEquiv f S.X₃ 0) w = z := AddEquiv.apply_symm_apply _ _
  have hh : (HFiniteEquiv f S.X₁ 1).symm (bdry hs 0 z) = bdry sp 0 w := by
    apply (HFiniteEquiv f S.X₁ 1).injective
    rw [AddEquiv.apply_symm_apply]
    change z.comp hs.extClass rfl = HFinite f S.X₁ 1 (w.comp sp.extClass rfl)
    rw [hclass]
    exact ((HFinite_comp f w hs.extClass rfl).trans
      (congrArg (fun b ↦ b.comp hs.extClass rfl) hw)).symm
  exact (congrArg (Sheaf.H.map a.τ₁ 1) hh).trans (bdry_naturality sp ht a 0 w)

end WeilConjectures.PoincareDuality.TraceFK
end

end
