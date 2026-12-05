-- Prove2me | Definitions.hex_92.hex_d3.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy2
-- name    : WeilConjectures_TraceFormula_ProjPNGoodHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:41:53.299342+00:00
-- url     : https://prove2.me/theorems/92d323b5-24b4-5a31-aff6-beb12c7c6314
-- title:
--   Restriction to the closed fibre of projective space: dimension zero
-- statement:
--   `Good` holds for $\mathbb P^0$ over the closed point of $\mathcal O^{sh}_t$ (`good_PS_zero`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_d0.Def_WeilConjectures_TraceFormula_ProjDegShift
import Definitions.hex_80.hex_b5.Def_WeilConjectures_TraceFormula_ProjMuSourceFibre
import Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
import Definitions.hex_05.hex_10.Def_WeilConjectures_Etale_IntegralLimitHeavy
import Definitions.hex_6e.hex_2b.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction to the closed fibre of projective space: dimension zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

section OSh

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Spec (.of A))

omit [PerfectField K] in
include K in

theorem good_PS_zero : Good (ProjSpace.map (OSh t) (κO t) 0) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing (OSh t) := WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh t
  have hg : Good (iO t) := fun F hF q ↦
    B7.gabber_complete (IsLocalRing.maximalIdeal (OSh t)) q F hF
  exact Good.of_arrowIso (iO t) (ProjSpace.map (OSh t) (κO t) 0) (ProjSpace.π (OSh t) 0)
    (ProjSpace.π (κO t) 0) (ProjSpace.isPullback_map (OSh t) (κO t) 0).w hg

end OSh

end WeilConjectures.TraceFormula.Proj


