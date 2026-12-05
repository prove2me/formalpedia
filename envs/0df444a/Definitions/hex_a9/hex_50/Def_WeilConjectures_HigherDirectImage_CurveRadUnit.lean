-- Prove2me | Definitions.hex_a9.hex_50.Def_WeilConjectures_HigherDirectImage_CurveRadUnit
-- name    : WeilConjectures_HigherDirectImage_CurveRadUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:40:03.521822+00:00
-- url     : https://prove2.me/theorems/a95018ac-515b-5782-89cf-11a3bdb2c4f0
-- title:
--   Restriction through the unit
-- statement:
--   For $g:Y\to X$, $\mathrm{res}_g(x)=h_g(x\circ\eta_F)$, and the stalk of the unit followed by the comparison map is the canonical isomorphism $F_{\bar s}\cong(g^*F)_{\bar t}$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction through the unit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

theorem res_eq_hfin_unit (F : SmallEtaleAbelianSheaf X) (q : ℕ)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q) :
    res g F q x = hfin g ((smallEtalePullback g).obj F) q
      (x.comp (Ext.mk₀ ((smallEtalePullbackPushforwardAdjunction g).unit.app F)) (add_zero q)) := by
  rw [hfin_apply, Gabber.res_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Adjunction.left_triangle_components, Ext.comp_mk₀_id]

section Radicial

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

variable {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']

lemma stalkMap_unit (t₀ : Spec (.of Ω') ⟶ Y) (F : SmallEtaleAbelianSheaf X)
    (z : ToType ((Scheme.pointSmallEtale (t₀ ≫ g)).sheafFiber.obj F)) :
    stalkMap g (t₀ ≫ g) ((smallEtalePullback g).obj F) ⟨t₀, rfl⟩
        ((Scheme.pointSmallEtale (t₀ ≫ g)).sheafFiber.map
          ((smallEtalePullbackPushforwardAdjunction g).unit.app F) z) =
      (sheafFiberPullbackIso g t₀).hom.app F z := by
  obtain ⟨V, x, σ, rfl⟩ :=
    (Scheme.pointSmallEtale (t₀ ≫ g)).toPresheafFiber_jointly_surjective z
  have U := ConcreteCategory.congr_hom (toPresheafFiber_sheafFiberPullbackIso_hom g t₀ F V x) σ
  simp only [ConcreteCategory.comp_apply] at U
  change stalkMap g (t₀ ≫ g) _ ⟨t₀, rfl⟩ ((Scheme.pointSmallEtale (t₀ ≫ g)).presheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction g).unit.app F).hom
      ((Scheme.pointSmallEtale (t₀ ≫ g)).toPresheafFiber V x F.obj σ)) =
    (sheafFiberPullbackIso g t₀).hom.app F
      ((Scheme.pointSmallEtale (t₀ ≫ g)).toPresheafFiber V x F.obj σ)
  erw [U, GrothendieckTopology.Point.toPresheafFiber_naturality_apply,
    toPresheafFiber_stalkMap_apply]
  rfl

variable [IsFinite g] [Surjective g] [UniversallyInjective g]

end Radicial

end WeilConjectures.HigherDirectImage.Res


