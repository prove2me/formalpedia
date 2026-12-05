-- Prove2me | Definitions.hex_12.hex_59.Def_WeilConjectures_TraceFormula_AdditivityProjStalkHeavy
-- name    : WeilConjectures_TraceFormula_AdditivityProjStalkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:14:55.002288+00:00
-- url     : https://prove2.me/theorems/12596d0b-331d-5cda-8177-3ac7a71212f7
-- title:
--   Stalks of higher direct images along projective morphisms
-- statement:
--   `projStalkHyp` proves `ProjStalkHyp`: for a perfect field $K$, a finitely generated $K$-algebra $A$, a closed subscheme $Y\subset\mathbb P^N_A$ with $f:Y\to\operatorname{Spec}A$, a separably closed geometric point $s$ of $\operatorname{Spec}A$ and a torsion sheaf $F$ on $Y$, the stalk of $R^qf_*F$ at $s$ is isomorphic to $\mathrm{Ext}^q(\mathbb Z,F|_{Y_{\bar s}})=H^q(Y_{\bar s},F)$, where $Y_{\bar s}$ (`fibreκ`) is the fibre of $Y$ over the closed point of the strict henselization at $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$ are the cohomology of the geometric fibre). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_9f.Def_WeilConjectures_TraceFormula_ProjStalkHeavy
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of higher direct images along projective morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projStalkHyp : ProjStalkHyp := by
  intro K _ _ A _ _ _ Y f N j _ hj Ω _ _ s q F hF
  exact ⟨stalkEquiv_projective K f N j ((PN.toSpec_eq_π A N) ▸ hj) s q F hF⟩

end WeilConjectures.TraceFormula.Additivity


