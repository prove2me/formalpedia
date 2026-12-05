-- Prove2me | Definitions.hex_2e.hex_79.Def_WeilConjectures_Etale_PullPlusShriekCompAssocDefs
-- name    : WeilConjectures_Etale_PullPlusShriekCompAssocDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:26:50.831163+00:00
-- url     : https://prove2.me/theorems/2e7981b0-4486-54df-931b-b6bf62b13a5d
-- title:
--   Transport of $h_!$ on $D^+$ along an equality of open immersions
-- statement:
--   If $h=h'$ are open immersions, then $h_!^+=h'^+_!$ on $D^+$.
-- source:
--   Transport along an equality of maps; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_fa.Def_WeilConjectures_Etale_OpenShriekUnitCompDefs
import Definitions.hex_3a.hex_7d.Def_WeilConjectures_Etale_PullPlusShriekCompIdLeftDefs
import Definitions.hex_d1.hex_56.Def_WeilConjectures_Etale_RestrCompPlusIso
import Definitions.hex_b2.hex_62.Def_WeilConjectures_Homological_PlusCompIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of $h_!$ on $D^+$ along an equality of open immersions -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)



namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance sq1fShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


/-- Equal open immersions give equal functors `h_!` on `D⁺`. -/
theorem pullPlus_shriek_congr {U Z : Scheme.{0}} {h h' : U ⟶ Z} [IsOpenImmersion h]
    [IsOpenImmersion h'] (e : h = h') : pullPlus (shriek h) = pullPlus (shriek h') := by
  subst e; rfl

end WeilConjectures.Etale


