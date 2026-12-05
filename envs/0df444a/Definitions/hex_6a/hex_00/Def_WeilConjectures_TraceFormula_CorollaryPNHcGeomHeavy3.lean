-- Prove2me | Definitions.hex_6a.hex_00.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy3
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:57.862461+00:00
-- url     : https://prove2.me/theorems/6a004ced-2172-57bc-b1fc-a3a0bee57f0c
-- title:
--   Comparison of compactly supported cohomology for the hyperplane complement
-- statement:
--   `pnHcCompareHyp` proves `PNHcCompareHyp ℓ` for every $\ell$, using the graph correspondence and the compact-support comparison for locally projective morphisms.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$ are the cohomology of the geometric fibre). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_dc.hex_f7.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_pnGeomHyp
import Theorems.hex_7f.hex_cd.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_pnHcCompareHyp_of_geom
import Definitions.hex_9e.hex_f1.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparison of compactly supported cohomology for the hyperplane complement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

variable (ℓ : ℕ)

theorem pnHcCompareHyp : PNHcCompareHyp ℓ := WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp_of_geom ℓ WeilConjectures.TraceFormula.ModEll.PNHc.pnGeomHyp

end WeilConjectures.TraceFormula.ModEll.PNHc


