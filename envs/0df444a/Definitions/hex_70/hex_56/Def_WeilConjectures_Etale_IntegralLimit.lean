-- Prove2me | Definitions.hex_70.hex_56.Def_WeilConjectures_Etale_IntegralLimit
-- name    : WeilConjectures_Etale_IntegralLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:40.764954+00:00
-- url     : https://prove2.me/theorems/7056c9d5-bf2f-5176-ae8b-d2cf577d7363
-- title:
--   Vanishing of pulled-back Ext classes through locally constant functions
-- statement:
--   For $g:Y\to Z$, an abelian group $M$ and a class $x\in\operatorname{Ext}^q(A,\mathcal{LC}_M)$ into the sheaf of locally constant $M$-valued functions on $Z$: if $x$ composed with the restriction map to $g_*\mathcal{LC}_M$ vanishes, then the pullback of $x$ along $g$ vanishes (`mapExactFunctor_eq_zero_of_comp_lcRestr`). Composing with an isomorphism does not change whether a pulled-back class vanishes.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_38.Def_WeilConjectures_Etale_IntegralLimitSys

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of pulled-back Ext classes through locally constant functions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open IntLim

theorem mapExactFunctor_eq_zero_of_comp_lcRestr {Z Y : Scheme.{u}} (g : Y ⟶ Z) (M : Ab.{u + 1})
    {A : SmallEtaleAbelianSheaf Z} {q : ℕ} (x : Ext A (LocConstU.LC (X := Z) M) q)
    (hx : x.comp (Ext.mk₀ (HenselPair.lcRestr g M)) (add_zero q) = 0) :
    x.mapExactFunctor (smallEtalePullback g) = 0 := by
  let φ := HenselPair.lcRestrFlat g M
  have h3 : extAdj (smallEtalePullbackPushforwardAdjunction g) A _ q
      (x.comp (Ext.mk₀ ((smallEtalePullbackPushforwardAdjunction g).unit.app
        (LocConstU.LC (X := Z) M))) (add_zero q)) =
        x.mapExactFunctor (smallEtalePullback g) := by
    rw [extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    erw [(smallEtalePullbackPushforwardAdjunction g).left_triangle_components]
    rw [Ext.comp_mk₀_id]
  have h1 : extAdj (smallEtalePullbackPushforwardAdjunction g) A _ q
      (x.comp (Ext.mk₀ (HenselPair.lcRestr g M)) (add_zero q)) = 0 := by
    rw [hx, map_zero]
  rw [HenselPair.lcRestr_eq, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    extAdj_comp_mk₀, h3] at h1
  have h2 := congrArg (fun y ↦ y.comp (Ext.mk₀ (inv φ)) (add_zero q)) h1
  simp only [Ext.zero_comp] at h2
  rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
    at h2

lemma mapExactFunctor_comp_iso_eq_zero_iff {Z Y : Scheme.{u}} (g : Y ⟶ Z)
    {A F G : SmallEtaleAbelianSheaf Z} {q : ℕ} (η : Ext A F q) (e : F ≅ G) :
    (η.comp (Ext.mk₀ e.hom) (add_zero q)).mapExactFunctor (smallEtalePullback g) = 0 ↔
      η.mapExactFunctor (smallEtalePullback g) = 0 := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  constructor
  · intro h
    have h2 := congrArg (fun y ↦ y.comp (Ext.mk₀ ((smallEtalePullback g).map e.inv)) (add_zero q)) h
    simp only [Ext.zero_comp] at h2
    rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Ext.comp_mk₀_id] at h2
  · intro h
    rw [h, Ext.zero_comp]

end WeilConjectures.Etale.B7


