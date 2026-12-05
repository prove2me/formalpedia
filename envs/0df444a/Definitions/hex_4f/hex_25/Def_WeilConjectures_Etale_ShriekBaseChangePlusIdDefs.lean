-- Prove2me | Definitions.hex_4f.hex_25.Def_WeilConjectures_Etale_ShriekBaseChangePlusIdDefs
-- name    : WeilConjectures_Etale_ShriekBaseChangePlusIdDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:13:43.694709+00:00
-- url     : https://prove2.me/theorems/4f252bd6-1f3e-5f92-a0d6-5ad5e56641c9
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`o3bc5gaShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale







set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale


section Lecture

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o3bc5gaShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end Lecture

end WeilConjectures.Etale


