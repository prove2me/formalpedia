-- Prove2me | Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite
-- name    : WeilConjectures_TraceFormula_ProjGoodFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:59.96615+00:00
-- url     : https://prove2.me/theorems/962355ad-cb55-56e6-8de7-ac270da764e9
-- title:
--   Restriction maps of torsion sheaves
-- statement:
--   Here `res g F q` is the restriction map $H^q(Y,F)\to H^q(Y_0,g^*F)$ and `Good g` means it is bijective for every torsion sheaf $F$ and every $q$. Bijectivity of `res` is invariant under isomorphism of sheaves and equality of maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_71.hex_d4.Def_WeilConjectures_HigherDirectImage_CurveResBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps of torsion sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Restriction along `g` is bijective in all degrees for every torsion sheaf. -/
def Good {Y₀ Y : Scheme.{u}} (g : Y₀ ⟶ Y) : Prop :=
  ∀ (F : SmallEtaleAbelianSheaf Y), HenselPair.IsTorsionSheaf F →
    ∀ q, Function.Bijective (GabberAffine.res g F q)

section Finite

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

end Finite

section Iso

lemma bijective_res_iff_of_iso {Y₀ Y : Scheme.{u}} (g : Y₀ ⟶ Y) {F F' : SmallEtaleAbelianSheaf Y}
    (e : F ≅ F') (q : ℕ) :
    Function.Bijective (GabberAffine.res g F q) ↔ Function.Bijective (GabberAffine.res g F' q) := by
  have hc : GabberAffine.res g F' q ∘ (fun z ↦ z.comp (Ext.mk₀ e.hom) (add_zero q)) =
      (fun z ↦ z.comp (Ext.mk₀ ((smallEtalePullback g).mapIso e).hom) (add_zero q)) ∘
        GabberAffine.res g F q := by
    funext x
    exact Gabber.res_comp_mk₀ _ _ e.hom q x
  rw [← Function.Bijective.of_comp_iff _ (CohPb.ext_postcomp_bijective e q), hc,
    Function.Bijective.of_comp_iff' (CohPb.ext_postcomp_bijective _ q)]

lemma bijective_res_congr {Z X : Scheme.{u}} {a a' : Z ⟶ X} (h : a = a')
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (GabberAffine.res a F q) ↔ Function.Bijective (GabberAffine.res a' F q) := by
  subst h
  rfl

variable {Y₀ Y Y₀' Y' : Scheme.{u}} (g : Y₀ ⟶ Y) (g' : Y₀' ⟶ Y') (e : Y' ⟶ Y) [IsIso e]
  (e₀ : Y₀' ⟶ Y₀) [IsIso e₀] (w : g' ≫ e = e₀ ≫ g)

end Iso

end WeilConjectures.TraceFormula.Proj


