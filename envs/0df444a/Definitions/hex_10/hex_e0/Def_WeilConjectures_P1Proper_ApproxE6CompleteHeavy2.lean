-- Prove2me | Definitions.hex_10.hex_e0.Def_WeilConjectures_P1Proper_ApproxE6CompleteHeavy2
-- name    : WeilConjectures_P1Proper_ApproxE6CompleteHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:52.104398+00:00
-- url     : https://prove2.me/theorems/10e00366-1713-5814-9b46-f5ca00182ae6
-- title:
--   Order-one approximation gives the extension of finite étale covers
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. The file proves: a noetherian local ring with the order-one approximation property along $\mathfrak m$ (Lean `AP₁Ideal`) satisfies `ESurj0A48`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_ap1_of_complete` (imported as a statement).
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, henselian Noetherian G-ring case, p. 19–20. Stacks Project, chapter Smoothing Ring Maps (chapter PDF compiled 2026-07-14), Theorem 13.1 (tag 07QY), p. 32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d8.hex_b7.Thm_WeilConjectures_P1Proper_ApproxE6_esurj0A48_of_ap1_of_complete
import Definitions.hex_20.hex_6c.Def_WeilConjectures_P1Proper_ApproxE6CompleteHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Order-one approximation gives the extension of finite étale covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

section Complete

theorem esurj0A48_of_isNoetherianRing_of_ap₁ (A : Type) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hAP : AP₁Ideal A (maximalIdeal A)) : ESurj0A48 A :=
  WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_ap1_of_complete hAP (completeCaseHyp_of_isNoetherianRing A)

end Complete

end WeilConjectures.P1Proper.ApproxE6


