-- Prove2me | Definitions.hex_4b.hex_6e.Def_WeilConjectures_PoincareDuality_FundSuccRestrConst
-- name    : WeilConjectures_PoincareDuality_FundSuccRestrConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:53.208372+00:00
-- url     : https://prove2.me/theorems/4b6efe56-3673-5265-9403-cd91431acb83
-- title:
--   Restriction of constant sheaves
-- statement:
--   `restrConstIso`: the restriction of a constant sheaf along an étale map is constant.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.FundSucc.RestrConst

variable {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1})

variable [Etale b]

/-- The restriction of the constant sheaf `A` along `b` is the constant sheaf `A`. -/
abbrev restrConstIso : (restr b).obj (const V A) ≅ const W A :=
  (restrIsoPullback b).app (const V A) ≪≫ constIso b A

end WeilConjectures.PoincareDuality.FundSucc.RestrConst


