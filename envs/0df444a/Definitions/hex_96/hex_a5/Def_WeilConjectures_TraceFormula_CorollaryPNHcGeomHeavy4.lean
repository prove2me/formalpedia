-- Prove2me | Definitions.hex_96.hex_a5.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy4
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T12:11:32.305185+00:00
-- url     : https://prove2.me/theorems/96a5ddca-f95e-5af4-93e8-9a26c007b85c
-- title:
--   Cohomological dimension of projective space from the projection hypotheses
-- statement:
--   `pnCdHyp_of'`: `RqConstrHyp ℓ` and `RqVanishHyp ℓ` imply `PNCdHyp ℓ` (the comparison hypothesis being supplied by `pnHcCompareHyp`).
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_48.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy4
import Definitions.hex_6a.hex_00.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of projective space from the projection hypotheses -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

variable (ℓ : ℕ)

theorem pnCdHyp_of' (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ) : PNCdHyp ℓ :=
  pnCdHyp_of ℓ hc hv (pnHcCompareHyp ℓ)

end WeilConjectures.TraceFormula.ModEll.PNHc


