-- Prove2me | Definitions.hex_ca.hex_ad.Def_WeilConjectures_Etale_LerayThroughOpenIsoDegreeZeroDiagramDefs
-- name    : WeilConjectures_Etale_LerayThroughOpenIsoDegreeZeroDiagramDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:29:38.529559+00:00
-- url     : https://prove2.me/theorems/caaddfec-292d-50cc-939b-1935966a083b
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`gdoShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_67.Def_WeilConjectures_Etale_LerayThroughOpenIso
import Definitions.hex_36.hex_31.Def_WeilConjectures_Etale_OpenExchangeDegreeZeroCoreDiagramDefs
import Definitions.hex_81.hex_bb.Def_WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback
import Definitions.hex_13.hex_1c.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteCompositorResolution
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance gdoShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


