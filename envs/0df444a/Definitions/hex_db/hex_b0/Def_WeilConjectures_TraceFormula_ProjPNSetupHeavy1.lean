-- Prove2me | Definitions.hex_db.hex_b0.Def_WeilConjectures_TraceFormula_ProjPNSetupHeavy1
-- name    : WeilConjectures_TraceFormula_ProjPNSetupHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:15.863154+00:00
-- url     : https://prove2.me/theorems/dbb0ef75-39fb-57e1-8848-2b48b3e7fab6
-- title:
--   Projective space over a strict henselization is locally noetherian
-- statement:
--   Projective space over $\mathcal O^{sh}_t$ is locally noetherian (`isLocallyNoetherian_PS`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projective space over a strict henselization is locally noetherian -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale MvPolynomial HomogeneousLocalization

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
theorem isLocallyNoetherian_PS (N : ℕ) : IsLocallyNoetherian (PS (OSh t) N) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing (OSh t) := WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh t
  exact LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π (OSh t) N)

end OSh

end WeilConjectures.TraceFormula.Proj


