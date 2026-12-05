-- Prove2me | Definitions.hex_cf.hex_5b.Def_WeilConjectures_Etale_P1StalkNoethHeavy
-- name    : WeilConjectures_Etale_P1StalkNoethHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:18:33.955889+00:00
-- url     : https://prove2.me/theorems/cf5be333-5f47-58ea-ae84-433017335bb1
-- title:
--   Stalks of $R^q\pi_*$ for $\mathbb P^1$ over a noetherian base
-- statement:
--   For a noetherian ring $A$ and a geometric point $s$ such that the vanishing hypothesis holds for $\mathcal O^{sh}_s$ and its maximal ideal, `stalkEquivP1_noeth` identifies the stalk at $s$ of $R^q\pi_*F$, $F$ torsion on $\mathbb P^1_A$, with the cohomology of $F$ on the closed fibre over $\mathcal O^{sh}_s$.
--
--   This is a heavy companion: it holds this construction, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_cf.hex_8f.Def_WeilConjectures_Etale_P1ClosedFibreBaseChangeHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $R^q\pi_*$ for $\mathbb P^1$ over a noetherian base -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

/-- The stalk of the higher direct image along the projective line over a noetherian base. -/
noncomputable def stalkEquivP1_noeth {A : Type u} [CommRing A] [IsNoetherianRing A] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (hV : ClosedFibreVanishing (OSh s) (IsLocalRing.maximalIdeal (OSh s)))
    (q : ℕ) (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage (P1.π A) q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology
          (P1 (OSh s ⧸ IsLocalRing.maximalIdeal (OSh s)))) (topEtale _))
        ((smallEtalePullback (iP1 (IsLocalRing.maximalIdeal (OSh s)))).obj
          ((smallEtalePullback (P1.bcMap A (OSh s))).obj F)) q :=
  stalkEquivP1_of_vanishing s hV q F hF

end WeilConjectures.Etale.P1BaseChange


