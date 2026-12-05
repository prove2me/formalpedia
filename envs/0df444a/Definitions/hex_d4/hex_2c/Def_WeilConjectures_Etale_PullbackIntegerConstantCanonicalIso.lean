-- Prove2me | Definitions.hex_d4.hex_2c.Def_WeilConjectures_Etale_PullbackIntegerConstantCanonicalIso
-- name    : WeilConjectures_Etale_PullbackIntegerConstantCanonicalIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:36.966148+00:00
-- url     : https://prove2.me/theorems/d42ccf83-8e64-555e-9c1e-805778779eee
-- title:
--   The pullback of the constant sheaf $\mathbb Z$ is the constant sheaf $\mathbb Z$
-- statement:
--   For a morphism of schemes $g:Y\to X$, `pullback_integerConstant_canonicalIso g` is an isomorphism $g^*\mathbb Z_X\cong\mathbb Z_Y$ of abelian sheaves on the small étale sites, where $\mathbb Z_X$ is the constant sheaf with value $\mathbb Z$.
--
--   **Formalization Note.** The value group is $\mathbb Z$ lifted to the universe of the sheaves (`ULift ℤ`).
-- source:
--   Stacks Project, chapter Modules on Sites (chapter PDF compiled 2026-07-14), Section 43 (Locally constant sheaves), Definition 43.1 (tag 093Q) and Lemma 43.2 (tag 093R), p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pullback of the constant sheaf $\mathbb Z$ is the constant sheaf $\mathbb Z$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

universe u

/-- The pullback of the constant sheaf `ℤ` along `g` is the constant sheaf `ℤ`. -/
def WeilConjectures.Etale.pullback_integerConstant_canonicalIso
    {X Y : Scheme.{u}} (g : Y ⟶ X) :
    (smallEtalePullback g).obj (const X (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≅
      const Y (AddCommGrpCat.of (ULift.{u + 1} ℤ)) := by
  exact constIso g (AddCommGrpCat.of (ULift.{u + 1} ℤ))


