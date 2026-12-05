-- Prove2me | Definitions.hex_6c.hex_5b.Def_WeilConjectures_PoincareDuality_TraceFKEtaleAugmentationAdjunctionCore
-- name    : WeilConjectures_PoincareDuality_TraceFKEtaleAugmentationAdjunctionCore
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:45.183401+00:00
-- url     : https://prove2.me/theorems/6c5b3c25-ca26-50fa-a9f0-8546405331e3
-- title:
--   Adjunction counits: transposes, uniqueness of left adjoints, and equivalences
-- statement:
--   - For an adjunction $F\dashv R$ and $v:X\to R(Y)$, the transpose of $F(v)\,\varepsilon_Y$ is $v$.
--   - For $F\dashv R$, $L\dashv S$ and $R\cong S$, the map $L(X)\to Y$ given by $L(v\,r)\,\varepsilon'_Y$ factors through the canonical isomorphism of left adjoints.
--   - The counit of the adjunction of an equivalence built from $\eta,\varepsilon$ is $\varepsilon$.
-- source:
--   Auxiliary material of this formalization (category theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Adjunction.Unique

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Adjunction counits: transposes, uniqueness of left adjoints, and equivalences -/

set_option autoImplicit false
set_option maxHeartbeats 400000
open CategoryTheory

namespace WeilConjectures.PoincareDuality.TraceFK.AugmentationAdjunction

theorem homEquiv_map_counit {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R)
    {X : C} {Y : D} (v : X ⟶ R.obj Y) :
    a.homEquiv X Y (F.map v ≫ a.counit.app Y) = v := by
  rw [← Adjunction.homEquiv_counit]
  exact (a.homEquiv X Y).apply_symm_apply v

theorem leftAdjointUniq_counit_factor {C D : Type*} [Category* C] [Category* D]
    {F L : C ⥤ D} {R S : D ⥤ C}
    (a : F ⊣ R) (b : L ⊣ S) (r : R ≅ S)
    {X : C} {Y : D} (v : X ⟶ R.obj Y) (m : L.obj X ⟶ Y)
    (hm : m = L.map (v ≫ r.hom.app Y) ≫ b.counit.app Y) :
    (a.leftAdjointUniq (b.ofNatIsoRight r.symm)).hom.app X ≫ m =
      F.map v ≫ a.counit.app Y := by
  let b' := b.ofNatIsoRight r.symm
  let c := a.leftAdjointUniq b'
  have hb : b'.counit.app Y = L.map (r.hom.app Y) ≫ b.counit.app Y := by
    calc
      _ = (b'.homEquiv _ Y).symm (𝟙 _) := (b'.homEquiv_symm_id Y).symm
      _ = _ := by
        rw [Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp,
          Adjunction.homEquiv_counit]
        rfl
  have hm' : m = L.map v ≫ b'.counit.app Y := by
    rw [hb, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    exact hm
  calc
    c.hom.app X ≫ m = c.hom.app X ≫ L.map v ≫ b'.counit.app Y := by
      rw [hm']
    _ = F.map v ≫ c.hom.app (R.obj Y) ≫ b'.counit.app Y := by
      rw [← c.hom.naturality_assoc v]
    _ = F.map v ≫ a.counit.app Y := by
      rw [Adjunction.leftAdjointUniq_hom_app_counit]

theorem equivalence_mk_counit_app {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D)
    (Y : D) :
    (CategoryTheory.Equivalence.mk F G η ε).toAdjunction.counit.app Y = ε.hom.app Y := by
  rfl

end WeilConjectures.PoincareDuality.TraceFK.AugmentationAdjunction


