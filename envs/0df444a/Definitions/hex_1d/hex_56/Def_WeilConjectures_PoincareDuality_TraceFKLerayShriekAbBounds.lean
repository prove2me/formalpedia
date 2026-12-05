-- Prove2me | Definitions.hex_1d.hex_56.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbBounds
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayShriekAbBounds
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:13:48.990192+00:00
-- url     : https://prove2.me/theorems/1d564bd1-0137-5407-971a-1e526be292a5
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (an unnamed local instance).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_ea.hex_6a.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients
import Definitions.hex_b1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKRightDerivedSingleAmplitude

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale



open WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek_1 {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.PoincareDuality.TraceFK


