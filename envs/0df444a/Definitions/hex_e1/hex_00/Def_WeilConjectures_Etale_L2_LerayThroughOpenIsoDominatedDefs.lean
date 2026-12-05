-- Prove2me | Definitions.hex_e1.hex_00.Def_WeilConjectures_Etale_L2_LerayThroughOpenIsoDominatedDefs
-- name    : WeilConjectures_Etale_L2_LerayThroughOpenIsoDominatedDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:25:51.240431+00:00
-- url     : https://prove2.me/theorems/e100fbb3-b863-53f6-82a3-c3b059b495d7
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`l2ShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_7a.Def_WeilConjectures_Etale_DominatedInnerIso
import Definitions.hex_38.hex_67.Def_WeilConjectures_Etale_LerayThroughOpenIso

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



namespace WeilConjectures.Etale.L2

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance l2ShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale.L2


