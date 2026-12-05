-- Prove2me | Definitions.hex_1c.hex_d8.Def_WeilConjectures_Etale_ClosedFibreP1VanishingHeavy2
-- name    : WeilConjectures_Etale_ClosedFibreP1VanishingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:44.239745+00:00
-- url     : https://prove2.me/theorems/1cd8df7d-7759-51ec-a541-0db896fe1b8d
-- title:
--   Vanishing on the closed fibre of $\mathbb P^1$ in degrees at least two, and from degree one
-- statement:
--   Under the same assumption, for $A$ noetherian, $J$ injective on $\mathbb P^1_A$ and $n\ne0$: $H^{q+2}(\mathbb P^1_{A/I},i^{*}J[n])=0$ (`closedFibreVanishing_succ_succ`); hence the full vanishing hypothesis follows from its degree-one case (`closedFibreVanishing_of_deg1`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H): the projective line over a henselian local ring, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_c1.Def_WeilConjectures_Etale_ClosedFibreP1VanishingHeavy1
import Definitions.hex_36.hex_ec.Def_WeilConjectures_Etale_P1VanishHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing on the closed fibre of $\mathbb P^1$ in degrees at least two, and from degree one -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.Henselization

variable (A : Type u) [CommRing A] (I : Ideal A)

variable {A I}

theorem closedFibreVanishing_succ_succ (hL : B7.IntegralLimitKill.{u}) [IsNoetherianRing A]
    (J : SmallEtaleAbelianSheaf (P1 A)) [Injective J] {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology (P1 (A ⧸ I))) (topEtale _))
      ((smallEtalePullback (iP1 I)).obj (tors J n)) (q + 2)) :=
  P1Vanish.vanish_closedFiber_ext (Nat.pos_of_ne_zero hn) (nsmul_id_tors J n)
    (P1Vanish.acyclic_tors J hn) (gabberHyp_of_integralLimitKill hL _)
    (gabberHyp_of_integralLimitKill hL _) q

theorem closedFibreVanishing_of_deg1 (hL : B7.IntegralLimitKill.{u}) [IsNoetherianRing A]
    (h1 : ClosedFibreVanishingDeg1 A I) : ClosedFibreVanishing A I := by
  intro J hJ n hn q
  cases q with
  | zero => exact h1 J hJ n hn
  | succ q => exact closedFibreVanishing_succ_succ hL J hn q

end WeilConjectures.Etale.P1BaseChange


