-- Prove2me | Definitions.hex_60.hex_86.Def_WeilConjectures_Etale_LerayTwoStepTopReadDefs
-- name    : WeilConjectures_Etale_LerayTwoStepTopReadDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:25.292832+00:00
-- url     : https://prove2.me/theorems/60864f7e-dbb0-51a5-9397-3552d58e042d
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`tShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_47.hex_50.Def_WeilConjectures_Etale_LerayProjectiveCompositionNatIsoCrossNatDefs
import Definitions.hex_9f.hex_02.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoCrossNaturalDefs
import Definitions.hex_6a.hex_3b.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoSingleDefs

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

local instance tShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


