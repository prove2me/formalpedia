-- Prove2me | Definitions.hex_25.hex_37.Def_WeilConjectures_Etale_StalkBaseChangeHeavy2
-- name    : WeilConjectures_Etale_StalkBaseChangeHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:13:47.525802+00:00
-- url     : https://prove2.me/theorems/25372f02-c159-50e3-94c8-b7cea1367715
-- title:
--   The limit comparison map expressed by pullback of Ext classes
-- statement:
--   Applying the exact pullback functor to an Ext class agrees with the explicit pullback of Ext classes (`pstar_eq_pbExt`), and the comparison map from a member of a cofiltered system to the limit is such a pullback (`mu_eq_pbExt`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4c.hex_df.Def_WeilConjectures_Etale_CohPullbackHeavy
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The limit comparison map expressed by pullback of Ext classes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim CohPb

lemma pstar_eq_pbExt {A B : Scheme.{u}} (a : A ⟶ B) (q : ℕ) (G : SmallEtaleAbelianSheaf B)
    (W : B.Etale) (x : Ext (freeSheaf (smallEtaleSiteTopology B) W) G q) :
    (Ext.mk₀ (pFreeIso a W).inv).comp (x.mapExactFunctor (pstar a)) (zero_add q) =
      (pbExt a q G W x).comp (Ext.mk₀ ((pstarIso a).inv.app G)) (add_zero q) := by
  rw [pbExt_eq_pstar, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app,
    Ext.comp_mk₀_id]

lemma mu_eq_pbExt {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I) x :
    ProLim.mu p hp q G j x = (Ext.mk₀ ((freeSheafFunctor _).map (gamma p hp j))).comp
      ((pbExt p q G (E.obj j) x).comp (Ext.mk₀ ((pstarIso p).inv.app G)) (add_zero q))
      (zero_add q) := by
  rw [mu_apply, ← pstar_eq_pbExt, ← Ext.mk₀_comp_mk₀_assoc]

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end WeilConjectures.Etale.ShStalk


