-- Prove2me | Definitions.hex_7c.hex_db.Def_WeilConjectures_Etale_P1BaseChangeFinalHeavy2
-- name    : WeilConjectures_Etale_P1BaseChangeFinalHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:48.02633+00:00
-- url     : https://prove2.me/theorems/7cdb995f-5fde-52d2-803c-12a58b50024b
-- title:
--   Stalks of $R^qf_*$ for $\mathbb P^1$ as cohomology of the geometric closed fibre
-- statement:
--   Under the same hypotheses, applied to the strict henselization $\mathcal O^{sh}_s$ at a geometric point $s$ of $\operatorname{Spec}A$, `stalkEquivP1_final` identifies the stalk at $s$ of $R^q\pi_*F$ ($\pi:\mathbb P^1_A\to\operatorname{Spec}A$) with the cohomology of the restriction of $F$ to the closed fibre over $\mathcal O^{sh}_s$.
--
--   This is a heavy companion: it holds this construction, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d8.Def_WeilConjectures_Etale_ClosedFibreP1VanishingHeavy2
import Definitions.hex_cf.hex_5b.Def_WeilConjectures_Etale_P1StalkNoethHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^qf_*$ for $\mathbb P^1$ as cohomology of the geometric closed fibre -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

/-- The stalk of the higher direct image along the projective line as cohomology of the closed fibre. -/
noncomputable def stalkEquivP1_final (hL : B7.IntegralLimitKill.{u}) {A : Type u} [CommRing A]
    [IsNoetherianRing A] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (h1 : ClosedFibreVanishingDeg1 (OSh s) (IsLocalRing.maximalIdeal (OSh s)))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  stalkEquivP1_noeth s (closedFibreVanishing_of_deg1 hL h1) q F hF

end WeilConjectures.Etale.P1BaseChange


