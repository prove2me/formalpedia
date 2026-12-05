-- Prove2me | Definitions.hex_d1.hex_21.Def_WeilConjectures_Etale_P1BaseChangeStalkHeavy
-- name    : WeilConjectures_Etale_P1BaseChangeStalkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:40.357725+00:00
-- url     : https://prove2.me/theorems/d121e3f3-f67c-5e76-84be-44dc010d5fb3
-- title:
--   Stalks of $R^q\pi_*$ for $\mathbb P^1$ under the two hypotheses at the strict henselization
-- statement:
--   For a geometric point $s$ with $\mathcal O^{sh}_s$ noetherian and satisfying the idempotent lifting and vanishing hypotheses for its maximal ideal, `stalkEquivP1` identifies the stalk at $s$ of $R^q\pi_*F$, $F$ torsion on $\mathbb P^1_A$, with the cohomology of $F$ on the closed fibre over $\mathcal O^{sh}_s$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cb.hex_bd.Def_WeilConjectures_Etale_P1BaseChangeHeavy
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^q\pi_*$ for $\mathbb P^1$ under the two hypotheses at the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Stalk

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The stalk of the higher direct image along the projective line as cohomology of the closed fibre. -/
def stalkEquivP1 [IsNoetherianRing (OSh s)]
    (hIdem : IdempotentLiftingHyp (OSh s) (IsLocalRing.maximalIdeal (OSh s)))
    (hV : ClosedFibreVanishing (OSh s) (IsLocalRing.maximalIdeal (OSh s)))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  (ShStalk.stalkEquiv s (P1.π A) q F).trans <| (yshEquiv s q F).trans <|
    resEquivP1 hIdem hV q _ (isTorsionSheaf_pullback _ hF)

end Stalk

end WeilConjectures.Etale.P1BaseChange


