-- Prove2me | Definitions.hex_be.hex_da.Def_WeilConjectures_Etale_LerayTwoStepTopReadKappaDefs
-- name    : WeilConjectures_Etale_LerayTwoStepTopReadKappaDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:55.464614+00:00
-- url     : https://prove2.me/theorems/beda9ce7-0793-5629-a8e2-98d1bdd978f8
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`tkShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_47.hex_50.Def_WeilConjectures_Etale_LerayProjectiveCompositionNatIsoCrossNatDefs
import Definitions.hex_9f.hex_02.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoCrossNaturalDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological





namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance tkShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


