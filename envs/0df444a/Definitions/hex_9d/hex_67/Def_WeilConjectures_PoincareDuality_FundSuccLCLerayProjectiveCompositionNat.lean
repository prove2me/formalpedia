-- Prove2me | Definitions.hex_9d.hex_67.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNat
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:13:58.214371+00:00
-- url     : https://prove2.me/theorems/9d678b95-9f4c-5590-a701-665776ab7b2e
-- title:
--   Composition of compactly supported pushforwards: setup
-- statement:
--   Preliminaries for the composition of compactly supported pushforwards.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2c.hex_07.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composition of compactly supported pushforwards: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale




namespace WeilConjectures.PoincareDuality.FundSucc.LC

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance shriekFiniteLimitsLerayCompNat {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

private lemma lerayShriekAb_congr {X T S : Scheme.{0}} {u v : X ⟶ T}
    [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v) (p : T ⟶ S) :
    lerayShriekAb u p = lerayShriekAb v p := by
  subst v
  rfl

end WeilConjectures.PoincareDuality.FundSucc.LC


