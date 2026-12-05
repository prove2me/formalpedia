-- Prove2me | Definitions.hex_9d.hex_73.Def_WeilConjectures_Etale_L5r_LerayOpenExchangeNatIsoInvRestrCompDefs
-- name    : WeilConjectures_Etale_L5r_LerayOpenExchangeNatIsoInvRestrCompDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:27.878893+00:00
-- url     : https://prove2.me/theorems/9d736770-e1b7-5e44-8b9f-f07074448eeb
-- title:
--   Transport of $R(h,g)_!$ along an equality of open immersions
-- statement:
--   If $h=h'$ are open immersions, then $R(h,g)_!=R(h',g)_!$ on $D^+$.
-- source:
--   Transport along an equality of maps; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_e8.Def_WeilConjectures_Etale_LerayOpenExchangeNatIsoInvRestrDefs
import Definitions.hex_2e.hex_79.Def_WeilConjectures_Etale_PullPlusShriekCompAssocDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of $R(h,g)_!$ along an equality of open immersions -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)

namespace WeilConjectures.Etale.L5r

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance l5rShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


/-- Equal open immersions give equal functors `R(h, g)_!`. -/
theorem shriekAb_congr {U Z W : Scheme.{0}} {h h' : U ⟶ Z} [IsOpenImmersion h] [IsOpenImmersion h']
    (e : h = h') (g : Z ⟶ W) : lerayShriekAb h g = lerayShriekAb h' g := by
  subst e; rfl

end WeilConjectures.Etale.L5r


