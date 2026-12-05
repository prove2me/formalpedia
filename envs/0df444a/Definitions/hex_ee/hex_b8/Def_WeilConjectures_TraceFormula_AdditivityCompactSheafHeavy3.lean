-- Prove2me | Definitions.hex_ee.hex_b8.Def_WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy3
-- name    : WeilConjectures_TraceFormula_AdditivityCompactSheafHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:25.258277+00:00
-- url     : https://prove2.me/theorems/eeb8af26-9b3c-5800-94e3-ca888d5339e7
-- title:
--   Higher direct images vanish over the open part when the base change is an isomorphism
-- statement:
--   If $p_W:p^{-1}(W)\to W$ is an isomorphism, then for every $n$ the restriction of $\mathrm{Fq}\,(n+1)\,G'$ to $W$ is zero (`isZero_restrFq_succ`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_84.hex_88.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_finite
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images vanish over the open part when the base change is an isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Setup

variable {X X' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)

lemma isZero_restrFq_succ [IsIso (bcW L p)] (n : ℕ)
    (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) :
    IsZero ((restr L.j).obj (Fq p L (n + 1) G')) :=
  (WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite (bcW L p) G' n).of_iso (restrFqIso p L _ G')

end Setup

end WeilConjectures.TraceFormula.Additivity


