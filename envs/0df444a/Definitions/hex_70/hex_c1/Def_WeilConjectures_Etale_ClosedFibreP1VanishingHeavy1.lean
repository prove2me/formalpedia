-- Prove2me | Definitions.hex_70.hex_c1.Def_WeilConjectures_Etale_ClosedFibreP1VanishingHeavy1
-- name    : WeilConjectures_Etale_ClosedFibreP1VanishingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:52.893154+00:00
-- url     : https://prove2.me/theorems/70c15cfa-fbff-5806-8d3b-bf7d691cc76b
-- title:
--   Gabber's surjectivity for henselizations of noetherian pairs
-- statement:
--   Assume the property that classes on $\operatorname{Spec}B/J$ die on the absolute integral closure. For a noetherian ring $B$ and an ideal $K$, restriction to the reduction of the henselization of $(B,K)$ is surjective on cohomology of torsion sheaves (`gabberHyp_of_integralLimitKill`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Definitions.hex_c4.hex_0d.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy2
import Definitions.hex_48.hex_0c.Def_WeilConjectures_Etale_P1VanishChartHeavy2
import Definitions.hex_d0.hex_53.Def_WeilConjectures_Etale_ClosedFibreP1Vanishing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gabber's surjectivity for henselizations of noetherian pairs -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.Henselization

theorem gabberHyp_of_integralLimitKill (hL : B7.IntegralLimitKill.{u}) {B : Type u} [CommRing B]
    [IsNoetherianRing B] (K : Ideal B) : P1Vanish.GabberHyp K := by
  have := WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization K
  exact P1Vanish.gabberHyp_of_killsRestrictedTorsionClasses K (B7.killsRestrictedTorsionClasses_of_integralLimitKill hL _)

variable (A : Type u) [CommRing A] (I : Ideal A)

variable {A I}

end WeilConjectures.Etale.P1BaseChange


