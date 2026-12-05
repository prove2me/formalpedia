-- Prove2me | Definitions.hex_76.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZero
-- name    : WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZero
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:13:51.117783+00:00
-- url     : https://prove2.me/theorems/76793105-89fb-5877-b521-a635e7c24ae7
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`preservesFiniteLimitsShriekFiniteLerayTruncationZero`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData
import Definitions.hex_b2.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance preservesFiniteLimitsShriekFiniteLerayTruncationZero {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.PoincareDuality.TraceFK


