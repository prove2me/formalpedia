-- Prove2me | Definitions.hex_19.hex_41.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:18.262871+00:00
-- url     : https://prove2.me/theorems/1941bee2-2c9d-54fd-b966-110ff0630399
-- title:
--   Cohomology after passing to the algebraic closure
-- statement:
--   For $\kappa$ separably closed and $Y$ over $\kappa$, $H^q(Y,F)\cong H^q(Y\times_\kappa\bar\kappa,F|)$ by restriction.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
import Definitions.hex_84.hex_b7.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology after passing to the algebraic closure -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (κ : Type u) [Field κ]

variable {κ} [IsSepClosed κ] {Y : Scheme.{u}} (c : Y ⟶ Spec (.of κ))

theorem bijective_res_algebraicClosure (F : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Function.Bijective (GabberAffine.res (pullback.fst c (specBar κ)) F q) := by
  have : IsIntegralHom (pullback.fst c (specBar κ)) := inferInstance
  have : Surjective (pullback.fst c (specBar κ)) := inferInstance
  have : UniversallyInjective (pullback.fst c (specBar κ)) :=
    MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ inferInstance
  exact WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo _ F q

end WeilConjectures.HigherDirectImage.Res


