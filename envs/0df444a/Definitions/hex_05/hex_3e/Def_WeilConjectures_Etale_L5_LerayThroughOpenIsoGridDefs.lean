-- Prove2me | Definitions.hex_05.hex_3e.Def_WeilConjectures_Etale_L5_LerayThroughOpenIsoGridDefs
-- name    : WeilConjectures_Etale_L5_LerayThroughOpenIsoGridDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:29:25.327653+00:00
-- url     : https://prove2.me/theorems/053e27a9-76a9-50d4-890e-83ca02c3bdea
-- title:
--   Transport of $R(h,g)_!$ along equalities of both maps
-- statement:
--   If $h=h'$ (open immersions) and $g=g'$, then $R(h,g)_!=R(h',g')_!$ on $D^+$.
-- source:
--   Transport along an equality of maps; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_ab.Def_WeilConjectures_Etale_L5ex_LerayOpenExchangeNatIsoInvVcompDefs
import Definitions.hex_38.hex_67.Def_WeilConjectures_Etale_LerayThroughOpenIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of $R(h,g)_!$ along equalities of both maps -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)

namespace WeilConjectures.Etale.L5

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance l5ShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

/-- Equal open immersions and equal maps give equal functors `R(h, g)_!`. -/
theorem shriekAb_congr₂ {U Z W : Scheme.{0}} {h h' : U ⟶ Z} [IsOpenImmersion h] [IsOpenImmersion h']
    {g g' : Z ⟶ W} (e : h = h') (e' : g = g') : lerayShriekAb h g = lerayShriekAb h' g' := by
  subst e e'; rfl

end WeilConjectures.Etale.L5


