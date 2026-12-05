-- Prove2me | Definitions.hex_d4.hex_42.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy2
-- name    : WeilConjectures_Etale_StalkBaseChangeSecHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:23:18.414648+00:00
-- url     : https://prove2.me/theorems/d442b81f-4a7c-5ae6-ba68-1bebadbb1fd2
-- title:
--   The limit comparison map and pullbacks of Ext classes
-- statement:
--   The comparison map to the limit, applied to a class pulled back along $a$ and precomposed with a map of free sheaves, equals the pullback along the composite (`mu_mk₀_pbExt`); and pulling back a limit class along $\varphi$ with $\varphi\circ p=a$ equals the pullback along $a$ of the original class (`mk₀_pbExt_mu`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_74.Def_WeilConjectures_Etale_StalkBaseChangeHeavy1
import Definitions.hex_25.hex_37.Def_WeilConjectures_Etale_StalkBaseChangeHeavy2
import Definitions.hex_86.hex_ad.Def_WeilConjectures_Etale_StalkBaseChangeSec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The limit comparison map and pullbacks of Ext classes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w u

open ProLim CohPb

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

lemma mu_mk₀_pbExt {Y Z : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (q : ℕ) (a : Y ⟶ Z) (G : SmallEtaleAbelianSheaf Z) (W : Z.Etale) (k : I)
    (t : E.obj k ⟶ (smallEtaleBaseChange a).obj W)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Z) W) G q) :
    ProLim.mu p hp q ((smallEtalePullback a).obj G) k
        ((Ext.mk₀ ((freeSheafFunctor _).map t)).comp (pbExt a q G W x) (zero_add q)) =
      (Ext.mk₀ ((freeSheafFunctor _).map
          (gamma p hp k ≫ (smallEtaleBaseChange p).map t ≫ (bcComp p a).inv.app W))).comp
        ((pbExt (p ≫ a) q G W x).comp
          (Ext.mk₀ ((smallEtalePullbackComp p a).hom.app G ≫ (pstarIso p).inv.app _))
          (add_zero q)) (zero_add q) := by
  rw [mu_eq_pbExt, pbExt_naturality, pbExt_pbExt]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀]
  rw [(freeSheafFunctor (smallEtaleSiteTopology c.pt)).map_comp,
    (freeSheafFunctor (smallEtaleSiteTopology c.pt)).map_comp]

lemma mk₀_pbExt_mu {Y T : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I) (φ : T ⟶ c.pt) (a : T ⟶ Y) (hφ : φ ≫ p = a)
    {U : T.Etale} (t₀ : U ⟶ (smallEtaleBaseChange φ).obj (topEt c.pt))
    {H : SmallEtaleAbelianSheaf T}
    (θ : (smallEtalePullback φ).obj ((smallEtalePullback p).obj G) ⟶ H)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) (E.obj j)) G q) :
    (Ext.mk₀ ((freeSheafFunctor _).map t₀)).comp
        ((pbExt φ q _ _ ((ProLim.mu p hp q G j x).comp (Ext.mk₀ ((pstarIso p).hom.app G))
          (add_zero q))).comp (Ext.mk₀ θ) (add_zero q)) (zero_add q) =
      (Ext.mk₀ ((freeSheafFunctor _).map (t₀ ≫ (smallEtaleBaseChange φ).map (gamma p hp j) ≫
          (bcComp φ p).inv.app (E.obj j) ≫ eqToHom (by rw [hφ])))).comp
        ((pbExt a q G (E.obj j) x).comp
          (Ext.mk₀ (eqToHom (by rw [hφ]) ≫ (smallEtalePullbackComp φ p).hom.app G ≫ θ))
          (add_zero q)) (zero_add q) := by
  rw [mu_eq_pbExt, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app,
    Ext.comp_mk₀_id, pbExt_naturality, pbExt_pbExt, pbExt_congr hφ.symm]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀,
    Category.assoc]
  rw [(freeSheafFunctor (smallEtaleSiteTopology T)).map_comp,
    (freeSheafFunctor (smallEtaleSiteTopology T)).map_comp,
    (freeSheafFunctor (smallEtaleSiteTopology T)).map_comp]

end WeilConjectures.Etale.ShStalk


