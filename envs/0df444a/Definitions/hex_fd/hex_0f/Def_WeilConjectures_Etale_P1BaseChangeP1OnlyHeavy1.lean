-- Prove2me | Definitions.hex_fd.hex_0f.Def_WeilConjectures_Etale_P1BaseChangeP1OnlyHeavy1
-- name    : WeilConjectures_Etale_P1BaseChangeP1OnlyHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:29:17.508512+00:00
-- url     : https://prove2.me/theorems/fd0f8661-d01d-5cd7-ada7-0330527228ff
-- title:
--   Restriction to the closed fibre of $\mathbb P^1$ is bijective given degree-one vanishing
-- statement:
--   Let $A$ be a noetherian henselian local ring with maximal ideal $\mathfrak m$ such that $H^1(\mathbb P^1_{A/\mathfrak m},i^{*}J[n])=0$ for every injective $J$ on $\mathbb P^1_A$ and $n\ne0$. For every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$, restriction to the closed fibre is bijective on $H^q$ (`bijective_res_P1_of_deg1`).
--
--   This is a heavy companion: it holds this statement, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_56.Def_WeilConjectures_Etale_IntegralLimit
import Theorems.hex_53.hex_83.Thm_WeilConjectures_Etale_B7_integralLimitKill
import Definitions.hex_71.hex_cb.Def_WeilConjectures_Etale_P1BaseChangeFinalHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction to the closed fibre of $\mathbb P^1$ is bijective given degree-one vanishing -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

theorem bijective_res_P1_of_deg1 {A : Type u} [CommRing A] [IsNoetherianRing A]
    [HenselianLocalRing A] (h1 : ClosedFibreVanishingDeg1 A (IsLocalRing.maximalIdeal A)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 (IsLocalRing.maximalIdeal A)) F q) :=
  bijective_res_P1_final WeilConjectures.Etale.B7.integralLimitKill h1 q F hF

end WeilConjectures.Etale.P1BaseChange


