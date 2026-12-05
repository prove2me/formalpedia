-- Prove2me | Definitions.hex_79.hex_1e.Def_WeilConjectures_Etale_cTc_LerayThroughOpenIsoCornerDefs
-- name    : WeilConjectures_Etale_cTc_LerayThroughOpenIsoCornerDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:45.609293+00:00
-- url     : https://prove2.me/theorems/791e57a8-3bea-59ca-9e17-ec03138b8f3f
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`cTcShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_5d.Def_WeilConjectures_Etale_L2c_LerayOpenExchangeNatIsoCocycleInnerDefs
import Definitions.hex_0c.hex_a4.Def_WeilConjectures_Etale_LerayCompositionViaModel
import Definitions.hex_c7.hex_8e.Def_WeilConjectures_Etale_LerayDominatedNatIsoCocycleDefs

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
open WeilConjectures.Etale




namespace WeilConjectures.Etale.cTc

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance cTcShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale.cTc


