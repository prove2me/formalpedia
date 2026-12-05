-- Prove2me | Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity
-- name    : WeilConjectures_Etale_StalkwiseInjectivity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:54.44231+00:00
-- url     : https://prove2.me/theorems/d14d15e0-6505-5b16-bd7e-3e4b89c2c6f4
-- title:
--   Injectivity of morphisms of étale sheaves at the geometric points over a point
-- statement:
--   - For an adjunction $L\dashv R$ and functors $F_x$, $F_y$ with $L\circ F_y\cong F_x$, $F_x$ applied to the unit has a retraction, hence is a monomorphism.
--   - `stk s`: the stalk functor at a geometric point $s$ with separably closed field.
--   - `InjOver φ x`: for every geometric point $s$ over $x$, the stalk of $\varphi$ at $s$ is a monomorphism; it passes to factors and is stable under composing with isomorphisms.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU): a map of étale sheaves is injective, surjective or an isomorphism iff it is so on all stalks at geometric points; a complex is exact iff it is exact on stalks, p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injectivity of morphisms of étale sheaves at the geometric points over a point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Unit

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {L : C ⥤ D} {R : D ⥤ C}
  (adj : L ⊣ R) {Fx : C ⥤ E} {Fy : D ⥤ E} (α : L ⋙ Fy ≅ Fx)

theorem map_unit_retraction (G : C) :
    Fx.map (adj.unit.app G) ≫
        (α.inv.app (R.obj (L.obj G)) ≫ Fy.map (adj.counit.app (L.obj G)) ≫ α.hom.app G) =
      𝟙 _ := by
  have h := α.inv.naturality (adj.unit.app G)
  simp only [Functor.comp_map] at h
  rw [← Category.assoc]
  erw [h]
  rw [Category.assoc, ← Category.assoc (Fy.map _), ← Fy.map_comp,
]
  have ht : L.map (adj.unit.app G) ≫ adj.counit.app (L.obj G) = 𝟙 _ :=
    adj.left_triangle_components G
  erw [ht, Fy.map_id, Category.id_comp, Iso.inv_hom_id_app]

include α in
theorem mono_map_unit (G : C) : Mono (Fx.map (adj.unit.app G)) :=
  (SplitMono.mk _ (map_unit_retraction adj α G)).mono

end Unit

/-- The stalk functor at a geometric point. -/
abbrev stk {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    SmallEtaleAbelianSheaf X ⥤ Ab.{u + 1} :=
  sf (Scheme.pointSmallEtale s)

/-- A morphism of étale sheaves is injective on stalks at every geometric point over `x`. -/
def InjOver {X : Scheme.{u}} {G H : SmallEtaleAbelianSheaf X} (φ : G ⟶ H) (x : X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X), s default = x →
    Mono ((stk s).map φ)

variable {X : Scheme.{u}}

lemma injOver_of_comp {G H H' : SmallEtaleAbelianSheaf X} {φ : G ⟶ H} {ψ : H ⟶ H'} {x : X}
    (h : InjOver (φ ≫ ψ) x) : InjOver φ x := by
  intro Ω _ _ s hs
  have := h Ω s hs
  rw [Functor.map_comp] at this
  exact mono_of_mono _ ((stk s).map ψ)

lemma injOver_comp_of_isIso {G H H' : SmallEtaleAbelianSheaf X} {φ : G ⟶ H} (ψ : H ⟶ H')
    [IsIso ψ] {x : X} (h : InjOver φ x) : InjOver (φ ≫ ψ) x := by
  intro Ω _ _ s hs
  have := h Ω s hs
  rw [Functor.map_comp]
  infer_instance

local instance hasFiniteBiproducts_sheaf (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

end WeilConjectures.Etale.Embed


