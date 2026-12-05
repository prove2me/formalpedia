-- Prove2me | Definitions.hex_be.hex_3e.Def_WeilConjectures_CurveTrace_DiscreteFunctorInjectives
-- name    : WeilConjectures_CurveTrace_DiscreteFunctorInjectives
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:50.463546+00:00
-- url     : https://prove2.me/theorems/be3e6992-9f63-4a0b-8daa-30bf0578dfaa
-- title:
--   Projective and injective objects of a category of families, and enough injectives
-- statement:
--   Let $I$ be a type and $\mathcal C$ an abelian category. Functors $\mathrm{Discrete}(I)\to\mathcal C$ are families $(M_i)_{i\in I}$ of objects.
--
--   - A family whose members are all projective is projective in the functor category.
--   - A family whose members are all injective is injective in the functor category.
--   - If $\mathcal C$ has enough injectives, so does the category of families: $M$ embeds into the family of chosen injective hulls $M_i\hookrightarrow J(M_i)$.
--
--   All three are registered as instances.
--
--   **Formalization Note.** The category of families is `Discrete I ⥤ C`; the chosen embedding is Mathlib's `Injective.ι`. No hypothesis on $I$ (any type).
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projective and injective objects of a category of families, and enough injectives -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DiscreteHomological

variable {I : Type*} {C : Type*} [Category* C] [Abelian C]

/-- A family of projective objects is projective in `Discrete I ⥤ C`. Registered as an instance. -/
instance projective (P : Discrete I ⥤ C) [∀ i, Projective (P.obj i)] : Projective P where
  factors f e _ := ⟨Discrete.natTrans (fun i => Projective.factorThru (f.app i) (e.app i)), by
    apply NatTrans.ext
    funext i
    exact Projective.factorThru_comp _ _⟩

/-- A family of injective objects is injective in `Discrete I ⥤ C`. Registered as an instance. -/
instance injective (J : Discrete I ⥤ C) [∀ i, Injective (J.obj i)] : Injective J where
  factors g f _ := ⟨Discrete.natTrans (fun i => Injective.factorThru (g.app i) (f.app i)), by
    apply NatTrans.ext
    funext i
    exact Injective.comp_factorThru _ _⟩

/-- If `C` has enough injectives, so has `Discrete I ⥤ C`. Registered as an instance. -/
instance enoughInjectives [EnoughInjectives C] : EnoughInjectives (Discrete I ⥤ C) where
  presentation M := ⟨{
    J := Discrete.functor fun i => Injective.under (M.obj ⟨i⟩)
    f := Discrete.natTrans fun i => Injective.ι (M.obj i)
    injective := by
      have (i : Discrete I) : Injective
          ((Discrete.functor fun i => Injective.under (M.obj ⟨i⟩)).obj i) := by
        dsimp
        infer_instance
      infer_instance
    mono := by
      have (i : Discrete I) : Mono
          ((Discrete.natTrans (F := M)
            (G := Discrete.functor fun i => Injective.under (M.obj ⟨i⟩))
            (fun i => Injective.ι (M.obj i))).app i) :=
        Injective.ι_mono _
      exact NatTrans.mono_of_mono_app _ }⟩

end WeilConjectures.CurveTrace.DiscreteHomological


