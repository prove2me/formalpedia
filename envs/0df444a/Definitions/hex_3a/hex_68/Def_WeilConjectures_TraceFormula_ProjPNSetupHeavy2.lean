-- Prove2me | Definitions.hex_3a.hex_68.Def_WeilConjectures_TraceFormula_ProjPNSetupHeavy2
-- name    : WeilConjectures_TraceFormula_ProjPNSetupHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:47.511155+00:00
-- url     : https://prove2.me/theorems/3a68ed13-8526-5213-bcd9-ea46e0ef1817
-- title:
--   Surjectivity on strict henselizations of projective space
-- statement:
--   `HasESurj` holds for projective space over $\mathcal O^{sh}_t$ (`hasESurj_PS`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_61.hex_c3.Thm_WeilConjectures_TraceFormula_Proj_hasESurj_Ysh
import Definitions.hex_15.hex_28.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy1
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations of projective space -/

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

include K in

theorem hasESurj_PS (N : ℕ) : HasESurj (PS (OSh t) N) :=
  HasESurj.of_etale (isPullback_PS_tc t N).isoPullback.hom
    (WeilConjectures.TraceFormula.Proj.hasESurj_Ysh K (ProjSpace.π A N) t)

end OSh

end WeilConjectures.TraceFormula.Proj


