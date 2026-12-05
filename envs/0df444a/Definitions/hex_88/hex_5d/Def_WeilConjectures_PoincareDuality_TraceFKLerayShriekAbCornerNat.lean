-- Prove2me | Definitions.hex_88.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNat
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCornerNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:35:26.130726+00:00
-- url     : https://prove2.me/theorems/885da0fd-05a6-5d0e-9b99-db05fa1d1dd3
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`preservesFiniteLimitsShriekLerayShriekAbCornerNat`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale



namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance preservesFiniteLimitsShriekLerayShriekAbCornerNat {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.PoincareDuality.TraceFK


