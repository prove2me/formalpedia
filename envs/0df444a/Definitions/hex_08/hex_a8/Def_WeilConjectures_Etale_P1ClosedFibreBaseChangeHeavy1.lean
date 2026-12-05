-- Prove2me | Definitions.hex_08.hex_a8.Def_WeilConjectures_Etale_P1ClosedFibreBaseChangeHeavy1
-- name    : WeilConjectures_Etale_P1ClosedFibreBaseChangeHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:29.307179+00:00
-- url     : https://prove2.me/theorems/08a89047-13ac-59eb-bf04-983e07474d9b
-- title:
--   Restriction to the closed fibre of $\mathbb P^1$ over a henselian local ring
-- statement:
--   Let $A$ be a noetherian henselian local ring such that for every injective sheaf $J$ on $\mathbb P^1_A$, every $n\ne0$ and every $q$, $H^{q+1}(\mathbb P^1_{A/\mathfrak m},i^{*}J[n])=0$. For every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$, restriction to the closed fibre is bijective on $H^q$ (`bijective_res_P1_local_of_vanishing`).
--
--   This is a heavy companion: it holds this statement, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_23.Def_WeilConjectures_Etale_IdempotentLiftingP1
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_cb.hex_bd.Def_WeilConjectures_Etale_P1BaseChangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction to the closed fibre of $\mathbb P^1$ over a henselian local ring -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

theorem bijective_res_P1_local_of_vanishing {A : Type u} [CommRing A] [IsNoetherianRing A]
    [HenselianLocalRing A] (hV : ClosedFibreVanishing A (IsLocalRing.maximalIdeal A)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 (IsLocalRing.maximalIdeal A)) F q) :=
  bijective_res_P1_local idempotentLiftingHyp_of_finite hV q F hF

end WeilConjectures.Etale.P1BaseChange


