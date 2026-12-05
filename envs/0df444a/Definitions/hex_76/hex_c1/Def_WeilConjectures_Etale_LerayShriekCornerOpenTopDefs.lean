-- Prove2me | Definitions.hex_76.hex_c1.Def_WeilConjectures_Etale_LerayShriekCornerOpenTopDefs
-- name    : WeilConjectures_Etale_LerayShriekCornerOpenTopDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T12:11:00.585149+00:00
-- url     : https://prove2.me/theorems/76c1e7d6-b569-580f-ba96-a53518f0b6f7
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`r2cMainShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_be.hex_8a.Def_WeilConjectures_Etale_LerayOpenExchangeNatIsoTrivialInvAppDefs
import Definitions.hex_43.hex_cd.Def_WeilConjectures_Etale_LerayShriekCornerAppDefs
import Definitions.hex_54.hex_3d.Def_WeilConjectures_Etale_LerayShriekCornerOpenZeroTailDefs
import Definitions.hex_9f.hex_02.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoCrossNaturalDefs
import Definitions.hex_6a.hex_3b.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoSingleDefs
import Definitions.hex_66.hex_33.Def_WeilConjectures_Etale_ShriekHigherNatIsoIdZeroAppDefs
import Definitions.hex_79.hex_1e.Def_WeilConjectures_Etale_cTc_LerayThroughOpenIsoCornerDefs
import Definitions.hex_29.hex_5f.Def_WeilConjectures_Homological_DerivedPushCompositionNatIsoIdRightDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale








namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance r2cMainShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

end WeilConjectures.Etale


