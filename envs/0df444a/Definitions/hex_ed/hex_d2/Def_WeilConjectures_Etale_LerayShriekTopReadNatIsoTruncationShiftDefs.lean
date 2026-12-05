-- Prove2me | Definitions.hex_ed.hex_d2.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoTruncationShiftDefs
-- name    : WeilConjectures_Etale_LerayShriekTopReadNatIsoTruncationShiftDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:26:16.073149+00:00
-- url     : https://prove2.me/theorems/edd2f7ed-39c5-5604-a25f-309a47519f90
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`tzqShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_89.hex_f2.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoBaseChangeDefs
import Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
import Definitions.hex_28.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNat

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
open WeilConjectures.Etale WeilConjectures.Homological





namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance tzqShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


