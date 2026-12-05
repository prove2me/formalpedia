-- Prove2me | Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
-- name    : WeilConjectures_CurveTrace_InjectiveCoefficientMaps
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:52.675604+00:00
-- url     : https://prove2.me/theorems/d9b8b732-5779-5920-8e1d-3501aaa2373a
-- title:
--   The chosen map of injective resolutions over a morphism of objects
-- statement:
--   Let $\mathcal C$ be an abelian category, $A\to R^\bullet$ and $B\to S^\bullet$ injective resolutions, and $a:A\to B$.
--
--   - A morphism of resolutions over $a$, given by Mathlib's chosen lift `InjectiveResolution.desc`, and its underlying map of cochain complexes $\bar a:R^\bullet\to S^\bullet$.
--   - Compatibility with the augmentations: $(A[0]\to R^\bullet)\circ\bar a=a[0]\circ(B[0]\to S^\bullet)$ (diagrammatic order).
--
--   The lift is unique up to homotopy, which is not stated here.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 18.6 (tag 013P), p. 65, for the existence of the lift. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The chosen map of injective resolutions over a morphism of objects -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] {A B : C}
  (R : InjectiveResolution A) (S : InjectiveResolution B) (a : A ⟶ B)

/-- The morphism of injective resolutions over `a : A ⟶ B` given by the chosen lift. -/
def injectiveCoefficientHom : InjectiveResolution.Hom R S a where
  hom := InjectiveResolution.desc a S R
  ι_f_zero_comp_hom_f_zero := by
    simpa only [CochainComplex.single₀_map_f_zero] using InjectiveResolution.desc_commutes_zero a S R

/-- The map of cochain complexes between injective resolutions induced by `a : A ⟶ B`. -/
def injectiveCoefficientMap : R.cochainComplex ⟶ S.cochainComplex :=
  (injectiveCoefficientHom R S a).hom'

theorem injectiveCoefficientMap_augmentation :
    R.ι' ≫ injectiveCoefficientMap R S a = (CochainComplex.singleFunctor C 0).map a ≫ S.ι' :=
  (injectiveCoefficientHom R S a).ι'_comp_hom'

end WeilConjectures.CurveTrace


