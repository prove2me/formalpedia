-- Prove2me | Definitions.hex_cf.hex_8f.Def_WeilConjectures_Etale_P1ClosedFibreBaseChangeHeavy2
-- name    : WeilConjectures_Etale_P1ClosedFibreBaseChangeHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:12:15.307735+00:00
-- url     : https://prove2.me/theorems/cf8fea36-dc70-5737-852d-fa53f4a16178
-- title:
--   Stalks of $R^q\pi_*$ for $\mathbb P^1$ from the vanishing hypothesis at the strict henselization
-- statement:
--   For a geometric point $s$ of $\operatorname{Spec}A$ with $\mathcal O^{sh}_s$ noetherian satisfying the vanishing hypothesis for its maximal ideal, `stalkEquivP1_of_vanishing` identifies the stalk at $s$ of $R^q\pi_*F$ ($\pi:\mathbb P^1_A\to\operatorname{Spec}A$, $F$ torsion) with the cohomology of $F$ restricted to the closed fibre of $\mathbb P^1$ over $\mathcal O^{sh}_s$.
--
--   This is a heavy companion: it holds this construction, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_23.Def_WeilConjectures_Etale_IdempotentLiftingP1
import Definitions.hex_d1.hex_21.Def_WeilConjectures_Etale_P1BaseChangeStalkHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^q\pi_*$ for $\mathbb P^1$ from the vanishing hypothesis at the strict henselization -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

/-- The stalk of the higher direct image along the projective line as cohomology of the closed fibre. -/
noncomputable def stalkEquivP1_of_vanishing {A : Type u} [CommRing A] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) [IsNoetherianRing (OSh s)]
    (hV : ClosedFibreVanishing (OSh s) (IsLocalRing.maximalIdeal (OSh s)))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  stalkEquivP1 s idempotentLiftingHyp_of_finite hV q F hF

end WeilConjectures.Etale.P1BaseChange


