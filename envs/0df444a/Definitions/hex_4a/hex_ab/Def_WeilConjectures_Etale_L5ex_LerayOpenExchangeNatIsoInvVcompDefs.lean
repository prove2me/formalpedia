-- Prove2me | Definitions.hex_4a.hex_ab.Def_WeilConjectures_Etale_L5ex_LerayOpenExchangeNatIsoInvVcompDefs
-- name    : WeilConjectures_Etale_L5ex_LerayOpenExchangeNatIsoInvVcompDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:03:38.914757+00:00
-- url     : https://prove2.me/theorems/4aab28c9-ef22-5ea0-b473-119eb2155c2d
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`l5exShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_73.Def_WeilConjectures_Etale_L5r_LerayOpenExchangeNatIsoInvRestrCompDefs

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




namespace WeilConjectures.Etale.L5ex

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance l5exShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


end WeilConjectures.Etale.L5ex


