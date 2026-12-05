-- Prove2me | solution 1 for WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_reading
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:31.873374+00:00
-- url     : https://prove2.me/submissions/f28b9db5-8ab3-4247-aa53-25c1c01bce1e

import Mathlib
import Definitions.hex_91.hex_86.Def_WeilConjectures_Etale_EtaleTransposition_EtaleShriekTrace
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_reading`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.EtaleTransposition

universe w v u

private theorem reading_core {C D : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [EnoughInjectives C] [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    (σ : F ⟶ F') {A B B' : C} (e : B ≅ B') {r s n : ℕ} (h : r + s = n)
    (z : Ext A B s) {P0 : D} (y : Ext P0 (F.obj A) r) :
    ((y.comp ((z.comp (Ext.mk₀ e.hom) (add_zero s)).mapExactFunctor F) h).comp
        (Ext.mk₀ (F.map e.inv)) (add_zero n)).comp (Ext.mk₀ (σ.app B)) (add_zero n) =
      (y.comp (Ext.mk₀ (σ.app A)) (add_zero r)).comp (z.mapExactFunctor F') h := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero y (z.mapExactFunctor F) (Ext.mk₀ (F.map e.hom)) h,
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (F.map e.hom)) (Ext.mk₀ (F.map e.inv)),
    Ext.mk₀_comp_mk₀, ← F.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
    Ext.comp_mk₀_id, Ext.comp_assoc_of_third_deg_zero,
    FinPush.mapExactFunctor_natTrans F F' σ z, Ext.comp_assoc_of_second_deg_zero]

end WeilConjectures.Etale.EtaleTransposition

open WeilConjectures.Etale.EtaleTransposition in
open WeilConjectures WeilConjectures.Etale WeilConjectures.Etale.EtaleTransposition in

/-- Reading the compact pairing after étale restriction -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {P W U : Scheme.{0}} (a : W ⟶ P) [Etale a] (u : U ⟶ W) [Etale u]
    {G : SmallEtaleAbelianSheaf W} {r s n : ℕ} (h : r + s = n)
    (Tr : SmallEtaleCohomology P ((shriek a).obj (qSh ℓ W)) n →+ QlZl ℓ)
    (x : Ext G (qSh ℓ W) s)
    (y : SmallEtaleCohomology P ((shriek (u ≫ a)).obj ((restr u).obj G)) r) :
    WeilConjectures.Etale.EtaleTransposition.compactPairing ℓ (u ≫ a) h
        (WeilConjectures.Etale.EtaleTransposition.etaleTopTrace ℓ a u Tr)
        (WeilConjectures.Etale.EtaleTransposition.etaleRestrictExt ℓ u x) y =
      Tr (Sheaf.H.map (WeilConjectures.Etale.EtaleTransposition.etaleShriekTrace a u (qSh ℓ W)) n
        ((Sheaf.H.map ((shriekCompIso u a).hom.app ((restr u).obj G)) r y).comp
          (((x.mapExactFunctor (restr u)).mapExactFunctor (shriek u)).mapExactFunctor (shriek a))
          h)) := by
  unfold compactPairing etaleTopTrace compactEtaleTrace etaleRestrictExt
  simp only [AddMonoidHom.comp_apply, Sheaf.H.map_apply]
  rw [reading_core (shriek (u ≫ a)) (shriek u ⋙ shriek a) (shriekCompIso u a).hom
    (qRestrIso ℓ u) h (x.mapExactFunctor (restr u)) y,
    WeilConjectures.Etale.mapExactFunctor_functor_comp]
end

end
