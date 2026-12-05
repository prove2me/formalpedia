-- Prove2me | Definitions.hex_a6.hex_78.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy2
-- name    : WeilConjectures_TraceFormula_ProjGoodFiniteHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:24:20.79331+00:00
-- url     : https://prove2.me/theorems/a678c73d-c051-5783-b4dc-afe79f982b2d
-- title:
--   Restriction maps and finite pushforward
-- statement:
--   For a finite morphism $f$ in a pullback square, restriction of $f_*G$ along $g$ is bijective iff restriction of $G$ along the base change $g'$ is (`bijective_res_push_iff`, `Good.push`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_db.hex_22.Thm_WeilConjectures_HigherDirectImage_Res_hfin_bijective
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_70.hex_cd.Def_WeilConjectures_HigherDirectImage_CurveResBCHeavy
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps and finite pushforward -/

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

include h in

theorem bijective_res_push_iff [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Function.Bijective (GabberAffine.res g' G q) ↔
      Function.Bijective (GabberAffine.res g ((smallEtalePushforward f).obj G) q) := by
  have : IsFinite f' := MorphismProperty.of_isPullback h ‹IsFinite f›
  have hc : GabberAffine.res g' G q ∘ Res.hfin f G q =
      Res.hfin f' ((smallEtalePullback g').obj G) q ∘
        (fun z ↦ z.comp (Ext.mk₀ (asIso ((bcMap h).app G)).hom) (add_zero q)) ∘
          GabberAffine.res g ((smallEtalePushforward f).obj G) q := by
    funext y
    exact Res.res_hfin h G q y
  rw [← Function.Bijective.of_comp_iff _ (WeilConjectures.HigherDirectImage.Res.hfin_bijective f G q), hc,
    Function.Bijective.of_comp_iff' (WeilConjectures.HigherDirectImage.Res.hfin_bijective f' _ q),
    Function.Bijective.of_comp_iff' (CohPb.ext_postcomp_bijective _ q)]

include h in

theorem Good.push [IsFinite f] (hg' : Good g') (G : SmallEtaleAbelianSheaf Y)
    (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    Function.Bijective (GabberAffine.res g ((smallEtalePushforward f).obj G) q) :=
  (bijective_res_push_iff h G q).1 (hg' G hG q)

end Finite

section Iso

variable {Y₀ Y Y₀' Y' : Scheme.{u}} (g : Y₀ ⟶ Y) (g' : Y₀' ⟶ Y') (e : Y' ⟶ Y) [IsIso e]
  (e₀ : Y₀' ⟶ Y₀) [IsIso e₀] (w : g' ≫ e = e₀ ≫ g)

end Iso

end WeilConjectures.TraceFormula.Proj


