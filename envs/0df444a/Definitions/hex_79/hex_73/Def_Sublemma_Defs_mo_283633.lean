-- Prove2me | Definitions.hex_79.hex_73.Def_Sublemma_Defs_mo_283633
-- name    : Sublemma_Defs_mo_283633
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:19.046976+00:00
-- url     : https://prove2.me/theorems/7973ff65-1586-5810-affb-762baa839898
-- title:
--   Definitions for An identity bimonad preserving finite limits and colimits
-- statement:
--   Supporting definitions for An identity bimonad preserving finite limits and colimits.
-- source:
--   https://mathoverflow.net/questions/283633

import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Equalizers

set_option autoImplicit false

namespace Sublemma.Defs.mo_283633
open CategoryTheory CategoryTheory.Limits

universe u v

structure Bimonad (C : Type u) [Category.{v} C] extends CategoryTheory.Monad C, Comonad C where
  distributive : toFunctor ⋙ toFunctor ⟶ toFunctor ⋙ toFunctor
  distributive_unit : ∀ X : C,
    η.app (toFunctor.obj X) ≫ distributive.app X = toFunctor.map (η.app X)
  distributive_counit : ∀ X : C,
    distributive.app X ≫ ε.app (toFunctor.obj X) = toFunctor.map (ε.app X)
  distributive_mul : ∀ X : C,
    μ.app (toFunctor.obj X) ≫ distributive.app X =
      toFunctor.map (distributive.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (μ.app X)
  distributive_comul : ∀ X : C,
    toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (distributive.app X) =
      distributive.app X ≫ δ.app (toFunctor.obj X)
  unit_counit : ∀ X : C, η.app X ≫ ε.app X = 𝟙 X
  mul_counit : ∀ X : C, μ.app X ≫ ε.app X = toFunctor.map (ε.app X) ≫ ε.app X
  unit_comul : ∀ X : C, η.app X ≫ δ.app X = η.app X ≫ η.app (toFunctor.obj X)
  mul_comul : ∀ X : C,
    μ.app X ≫ δ.app X = toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
      toFunctor.map (μ.app X)
end Sublemma.Defs.mo_283633


