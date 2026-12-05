-- Prove2me | Definitions.hex_66.hex_33.Def_WeilConjectures_Etale_ShriekHigherNatIsoIdZeroAppDefs
-- name    : WeilConjectures_Etale_ShriekHigherNatIsoIdZeroAppDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:03:34.217427+00:00
-- url     : https://prove2.me/theorems/6633596a-1104-5f3c-8fd4-eeb78e3db8c9
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`r2czShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale





namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance r2czShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


