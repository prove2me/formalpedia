-- Prove2me | Definitions.hex_55.hex_09.Def_WeilConjectures_HcMapEqZeroOfLerayModelDefs
-- name    : WeilConjectures_HcMapEqZeroOfLerayModelDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:17:26.521523+00:00
-- url     : https://prove2.me/theorems/5509cf1c-a138-51bc-9613-5600f6494090
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`hlCShriekExact`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_60.Def_WeilConjectures_PoincareDuality_FundSuccHcLeray
import Definitions.hex_bc.hex_ac.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib



attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance hlCShriekExact {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


