-- Prove2me | Definitions.hex_5c.hex_f3.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy2
-- name    : WeilConjectures_P1Proper_ApproxE6StrictHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:14.376237+00:00
-- url     : https://prove2.me/theorems/5cf3cc85-881c-5274-b900-fc3c159770af
-- title:
--   The descent-refinement hypothesis gives the extension of finite étale covers
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. `XDescentRefineHyp A` says: every proper $X$ over $A$ is the base change, along a local map $\varphi:A'\to A$ with `APClass A'`, of a proper $X'$ over $A'$, and for every finitely generated $\kappa(A')$-algebra $C$ with a map $\tau:C\to\kappa(A)$ over $\kappa(\varphi)$ there is a factorization $A'\to A_2\to A$ by local maps with `APClass A₂` such that $\tau$ factors through $\kappa(A_2)$. The file proves: `XDescentRefineHyp A` implies `ESurj0A48 A`, in particular for the strict henselization at a geometric point.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_xDescent_of_residueRefine` (imported as a statement).
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, henselian Noetherian G-ring case, p. 19–20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Theorems.hex_80.hex_59.Thm_WeilConjectures_P1Proper_ApproxE6_esurj0A48_of_xDescent_of_residueRefine
import Definitions.hex_10.hex_e0.Def_WeilConjectures_P1Proper_ApproxE6CompleteHeavy2
import Definitions.hex_1e.hex_d8.Def_WeilConjectures_P1Proper_ApproxE6Strict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The descent-refinement hypothesis gives the extension of finite étale covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

section Strict

open WeilConjectures.Etale.Henselization

theorem esurj0A48_of_xDescentRefineHyp (A : Type) [CommRing A] [IsLocalRing A]
    (h : XDescentRefineHyp A) : ESurj0A48 A :=
  WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_xDescent_of_residueRefine (fun A' _ _ ↦ APClass A')
    (fun A' _ _ h ↦ ⟨by have := h.1; exact esurj0A48_of_isNoetherianRing_of_ap₁ A' h.2, h.1⟩) h

theorem esurj0A48_OSh' {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ S) (h : XDescentRefineHyp (WeilConjectures.Etale.OSh s)) :
    ESurj0A48 (WeilConjectures.Etale.OSh s) :=
  esurj0A48_of_xDescentRefineHyp _ h

end Strict

end WeilConjectures.P1Proper.ApproxE6


