-- Prove2me | Definitions.hex_d3.hex_41.Def_WeilConjectures_Etale_StalkInjectivitySpread
-- name    : WeilConjectures_Etale_StalkInjectivitySpread
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:09.410187+00:00
-- url     : https://prove2.me/theorems/d3418009-20ef-5368-a2b5-df1f93573542
-- title:
--   Stalks of germs, and pointwise injectivity under pullback
-- statement:
--   For a morphism $\varphi:G\to H$ of abelian sheaves on $W_{ét}$, the stalk of $\varphi$ at a geometric point sends the germ of a section $k$ to the germ of $\varphi(k)$ (`stk_map_germ`). If $\varphi$ is injective on the stalks over $q(w)$, then $q^{*}\varphi$ is injective on the stalks over $w$ (`injOver_pullback`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_fb.hex_c9.Def_WeilConjectures_Etale_LocallyConstantStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of germs, and pointwise injectivity under pullback -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W : Scheme.{u}}

lemma stk_map_germ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (σ : Spec (.of Ω) ⟶ W)
    {G H : SmallEtaleAbelianSheaf W} (φ : G ⟶ H) (V : W.Etale)
    (v : (Scheme.pointSmallEtale σ).fiber.obj V) (k : ToType (G.obj.obj (op V))) :
    (stk σ).map φ ((Scheme.pointSmallEtale σ).toPresheafFiber V v G.obj k) =
      (Scheme.pointSmallEtale σ).toPresheafFiber V v H.obj (φ.hom.app (op V) k) :=
  GrothendieckTopology.Point.toPresheafFiber_naturality_apply _ φ.hom V v k

lemma injOver_pullback {X : Scheme.{u}} (q : W ⟶ X) {G H : SmallEtaleAbelianSheaf X}
    (φ : G ⟶ H) {w : W} (h : InjOver φ (q w)) : InjOver ((smallEtalePullback q).map φ) w := by
  intro Ω _ _ σ hσ
  have := h Ω (σ ≫ q) (by
    change q (σ default) = q w
    rw [hσ])
  rw [mono_map_iff_of_iso (sheafFiberPullbackIso q σ)] at this
  exact this

end WeilConjectures.Etale.Embed


