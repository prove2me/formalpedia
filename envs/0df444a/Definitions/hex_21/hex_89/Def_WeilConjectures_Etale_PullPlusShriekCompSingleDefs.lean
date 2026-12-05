-- Prove2me | Definitions.hex_21.hex_89.Def_WeilConjectures_Etale_PullPlusShriekCompSingleDefs
-- name    : WeilConjectures_Etale_PullPlusShriekCompSingleDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:24:56.230366+00:00
-- url     : https://prove2.me/theorems/21895b02-e8d2-5a0a-8130-72c591a8680d
-- title:
--   Extension by zero along an open immersion preserves finite limits and colimits (local instances)
-- statement:
--   - For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`r2csShriekLimits`).
--   - For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite colimits (`r2csShriekColimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits and colimits (local instances) -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale



namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance r2csShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

local instance r2csShriekColimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteColimits (shriek j) :=
  haveI := (shriekAdj j).leftAdjoint_preservesColimits
  inferInstance


end WeilConjectures.Etale


