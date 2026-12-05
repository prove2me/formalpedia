-- Prove2me | Definitions.hex_71.hex_cb.Def_WeilConjectures_Etale_P1BaseChangeFinalHeavy1
-- name    : WeilConjectures_Etale_P1BaseChangeFinalHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:42.227897+00:00
-- url     : https://prove2.me/theorems/71cbd0b5-bcea-5d3b-8473-e5bc1d45efb8
-- title:
--   Proper base change on $\mathbb P^1$ over a noetherian henselian local ring from degree one
-- statement:
--   Assume the property that classes on $\operatorname{Spec}B/J$ die on the absolute integral closure (`IntegralLimitKill`). Let $A$ be a noetherian henselian local ring such that the vanishing hypothesis holds in degree $q+1=1$ for its maximal ideal. For every torsion sheaf $F$ on $\mathbb P^1_A$ and every $q$, restriction $H^q(\mathbb P^1_A,F)\to H^q(\mathbb P^1_{A_0},F|)$ to the closed fibre is bijective (`bijective_res_P1_final`).
--
--   This is a heavy companion: it holds this statement, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_1c.hex_d8.Def_WeilConjectures_Etale_ClosedFibreP1VanishingHeavy2
import Definitions.hex_08.hex_a8.Def_WeilConjectures_Etale_P1ClosedFibreBaseChangeHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Proper base change on $\mathbb P^1$ over a noetherian henselian local ring from degree one -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1BaseChange

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1

theorem bijective_res_P1_final (hL : B7.IntegralLimitKill.{u}) {A : Type u} [CommRing A]
    [IsNoetherianRing A] [HenselianLocalRing A]
    (h1 : ClosedFibreVanishingDeg1 A (IsLocalRing.maximalIdeal A)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf (P1 A)) (hF : IsTorsionSheaf F) :
    Function.Bijective (GabberAffine.res (iP1 (IsLocalRing.maximalIdeal A)) F q) :=
  bijective_res_P1_local_of_vanishing (closedFibreVanishing_of_deg1 hL h1) q F hF

end WeilConjectures.Etale.P1BaseChange


