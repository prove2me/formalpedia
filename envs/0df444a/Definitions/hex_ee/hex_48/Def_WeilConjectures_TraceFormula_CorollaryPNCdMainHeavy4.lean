-- Prove2me | Definitions.hex_ee.hex_48.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy4
-- name    : WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:01:55.373737+00:00
-- url     : https://prove2.me/theorems/ee48f7d1-0a33-5164-875d-ae0fe53fccf2
-- title:
--   Cohomological dimension of projective space from the three hypotheses
-- statement:
--   `pnCdHyp_of`: `RqConstrHyp ℓ`, `RqVanishHyp ℓ` and `PNHcCompareHyp ℓ` imply `PNCdHyp ℓ`, by induction on $n$ (`pnCd_zero`, `pnCd_succ`).
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_85.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy1
import Definitions.hex_a7.hex_11.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of projective space from the three hypotheses -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

theorem pnCdHyp_of (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ) (hcmp : PNHcCompareHyp ℓ) :
    PNCdHyp ℓ := by
  intro Ω _ _ hℓ n
  induction n with
  | zero => exact fun G _ _ i hi ↦ pnCd_zero G i hi
  | succ n ih => exact fun G hG hℓG i hi ↦ pnCd_succ hℓ hc hv hcmp n ih G hG hℓG i hi

end WeilConjectures.TraceFormula.ModEll.PNCd


