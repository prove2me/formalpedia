-- Prove2me | Definitions.hex_54.hex_cb.Def_WeilConjectures_Etale_P1BaseChangeP1OnlyHeavy2
-- name    : WeilConjectures_Etale_P1BaseChangeP1OnlyHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:29:15.718506+00:00
-- url     : https://prove2.me/theorems/54cb168d-b079-5f40-83ab-cb15690a5ea1
-- title:
--   Stalks of $R^q\pi_*$ for $\mathbb P^1$ given degree-one vanishing at the strict henselization
-- statement:
--   For a noetherian ring $A$ and a geometric point $s$ such that the degree-one vanishing holds for $\mathcal O^{sh}_s$, `stalkEquivP1_of_deg1` identifies the stalk at $s$ of $R^q\pi_*F$ with the cohomology of $F$ restricted to the closed fibre over $\mathcal O^{sh}_s$.
--
--   This is a heavy companion: it holds this construction, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_56.Def_WeilConjectures_Etale_IntegralLimit
import Theorems.hex_53.hex_83.Thm_WeilConjectures_Etale_B7_integralLimitKill
import Definitions.hex_7c.hex_db.Def_WeilConjectures_Etale_P1BaseChangeFinalHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^q\pi_*$ for $\mathbb P^1$ given degree-one vanishing at the strict henselization -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

/-- The stalk of the higher direct image along the projective line, from degree-one vanishing. -/
noncomputable def stalkEquivP1_of_deg1 {A : Type u} [CommRing A] [IsNoetherianRing A] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (h1 : ClosedFibreVanishingDeg1 (OSh s) (IsLocalRing.maximalIdeal (OSh s)))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  stalkEquivP1_final WeilConjectures.Etale.B7.integralLimitKill s h1 q F hF

end WeilConjectures.Etale.P1BaseChange


