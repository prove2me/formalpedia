-- Prove2me | Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3
-- name    : WeilConjectures_TraceFormula_ProjPNGoodHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:45:03.331749+00:00
-- url     : https://prove2.me/theorems/3dd9f59e-0549-50bb-99ac-d3cdfc55a279
-- title:
--   Restriction to the closed fibre of projective space
-- statement:
--   `Good` holds for $\mathbb P^N$ over the closed point of $\mathcal O^{sh}_t$ for all $N$, and for every closed subscheme of it (`good_PS`, `good_closed_PS`). Here `Good g` means that the restriction map $H^q(Y,F)\to H^q(Y_0,g^*F)$ is bijective for every torsion sheaf $F$ and every $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_29.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy3
import Definitions.hex_ae.hex_8f.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy1
import Definitions.hex_92.hex_d3.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction to the closed fibre of projective space -/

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

include K in

theorem good_PS : ∀ N, Good (ProjSpace.map (OSh t) (κO t) N)
  | 0 => good_PS_zero K t
  | N + 1 => good_PS_succ K t N (good_PS N)

include K in

theorem good_closed_PS (N : ℕ) {Y Y₀ : Scheme.{0}} (j : Y ⟶ PS (OSh t) N)
    [IsClosedImmersion j] {g : Y₀ ⟶ Y} {j₀ : Y₀ ⟶ PS (κO t) N}
    (h : IsPullback g j₀ j (ProjSpace.map (OSh t) (κO t) N)) : Good g :=
  Good.of_finite h (good_PS K t N)

end OSh

end WeilConjectures.TraceFormula.Proj


