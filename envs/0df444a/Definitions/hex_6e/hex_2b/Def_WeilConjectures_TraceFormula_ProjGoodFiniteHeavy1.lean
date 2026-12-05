-- Prove2me | Definitions.hex_6e.hex_2b.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy1
-- name    : WeilConjectures_TraceFormula_ProjGoodFiniteHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:23:34.499431+00:00
-- url     : https://prove2.me/theorems/6e2b05bb-8003-5a3f-a975-9c0b29ee4476
-- title:
--   Restriction maps along compositions and isomorphisms
-- statement:
--   Restriction along $a\circ b$ is the composite of restrictions; bijectivity and `Good` are invariant under isomorphism of arrows.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps along compositions and isomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Finite

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

end Finite

section Iso

lemma bijective_res_comp_iff {Z Y X : Scheme.{u}} (a : Z ⟶ Y) (b : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (GabberAffine.res a ((smallEtalePullback b).obj F) q ∘
        GabberAffine.res b F q) ↔ Function.Bijective (GabberAffine.res (a ≫ b) F q) := by
  have hc : GabberAffine.res a ((smallEtalePullback b).obj F) q ∘ GabberAffine.res b F q =
      (fun z ↦ z.comp (Ext.mk₀ ((smallEtalePullbackComp a b).app F).hom) (add_zero q)) ∘
        GabberAffine.res (a ≫ b) F q := by
    funext x
    exact Res.res_comp a b F q x
  rw [hc, Function.Bijective.of_comp_iff' (CohPb.ext_postcomp_bijective _ q)]

variable {Y₀ Y Y₀' Y' : Scheme.{u}} (g : Y₀ ⟶ Y) (g' : Y₀' ⟶ Y') (e : Y' ⟶ Y) [IsIso e]
  (e₀ : Y₀' ⟶ Y₀) [IsIso e₀] (w : g' ≫ e = e₀ ≫ g)

include w in

theorem bijective_res_iff_of_arrowIso (F : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Function.Bijective (GabberAffine.res g F q) ↔
      Function.Bijective (GabberAffine.res g' ((smallEtalePullback e).obj F) q) := by
  have h1 := bijective_res_comp_iff g' e F q
  have h2 := bijective_res_comp_iff e₀ g F q
  rw [bijective_res_congr w F q] at h1
  rw [← h1, Function.Bijective.of_comp_iff _ (P1BaseChange.bijective_res_of_isIso e F q)] at h2
  rw [← h2, Function.Bijective.of_comp_iff' (P1BaseChange.bijective_res_of_isIso e₀ _ q)]

include w in

theorem Good.of_arrowIso [CompactSpace Y] [QuasiSeparatedSpace Y] (hg : Good g) : Good g' := by
  intro F hF q
  let G := (smallEtalePullback (inv e)).obj F
  have hG : HenselPair.IsTorsionSheaf G := P1BaseChange.isTorsionSheaf_pullback _ hF
  have h := (bijective_res_iff_of_arrowIso g g' e e₀ w G q).1 (hg G hG q)
  exact (bijective_res_iff_of_iso g' ((CohPb.pullbackInvCompIso e).app F) q).1 h

end Iso

end WeilConjectures.TraceFormula.Proj


