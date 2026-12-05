-- Prove2me | Definitions.hex_47.hex_50.Def_WeilConjectures_Etale_LerayProjectiveCompositionNatIsoCrossNatDefs
-- name    : WeilConjectures_Etale_LerayProjectiveCompositionNatIsoCrossNatDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:26:07.093524+00:00
-- url     : https://prove2.me/theorems/47505668-0339-5579-bf60-83074a238578
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`bc5e10bShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
import Definitions.hex_07.hex_5a.Def_WeilConjectures_Homological_TopReadShiftIso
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

local instance bc5e10bShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


