-- Prove2me | Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor
-- name    : WeilConjectures_CurveTrace_PerfectModuleHomFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:57.6454+00:00
-- url     : https://prove2.me/theorems/551f3bd1-9887-5ed9-9beb-97393165ce5f
-- title:
--   The linear Hom functor out of a fixed module, with values in abelian groups
-- statement:
--   For a ring $R$ and an $R$-module $P$ (in universe $0$), `moduleLinearHom P` is the functor from $R$-modules (in universe $1$) to abelian groups, $N\mapsto\operatorname{Hom}_R(P,N)$, acting by postcomposition; it is additive (instance `additive_moduleLinearHom`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The linear Hom functor out of a fixed module, with values in abelian groups -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {R : Type} [Ring R] (P : ModuleCat.{0} R)

/-- The functor `N ↦ Hom_R(P, N)` from `R`-modules to abelian groups. -/
def moduleLinearHom : ModuleCat.{1} R ⥤ Ab.{1} where
  obj N := AddCommGrpCat.of (P →ₗ[R] N)
  map f := AddCommGrpCat.ofHom
    { toFun u := f.hom.comp u
      map_zero' := by ext p; simp
      map_add' u v := by ext p; simp }
  map_id N := by apply AddCommGrpCat.ext; intro u; apply LinearMap.ext; intro p; rfl
  map_comp f g := by apply AddCommGrpCat.ext; intro u; apply LinearMap.ext; intro p; rfl

/-- The linear Hom functor is additive. -/
instance additive_moduleLinearHom : (moduleLinearHom P).Additive where
  map_add := by
    intro N Q f g
    apply AddCommGrpCat.ext
    intro u
    apply LinearMap.ext
    intro p
    rfl

end WeilConjectures.CurveTrace


