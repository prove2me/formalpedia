-- Prove2me | Definitions.hex_2a.hex_e2.Def_WeilConjectures_P1Proper_StrictDescentHeavy3
-- name    : WeilConjectures_P1Proper_StrictDescentHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:59.029279+00:00
-- url     : https://prove2.me/theorems/2ae20576-ee7c-5754-a0c0-60ba066876e4
-- title:
--   Descent-refinement from the approximation property of the neighbourhoods
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. `APClass A'` says that $A'$ is a noetherian local ring with the order-one approximation property along its maximal ideal (Lean `AP₁Ideal`). `XDescentRefineHyp A` says: every proper $X$ over $A$ is the base change, along a local map $\varphi:A'\to A$ with `APClass A'`, of a proper $X'$ over $A'$, and for every finitely generated $\kappa(A')$-algebra $C$ with a map $\tau:C\to\kappa(A)$ over $\kappa(\varphi)$ there is a factorization $A'\to A_2\to A$ by local maps with `APClass A₂` such that $\tau$ factors through $\kappa(A_2)$. For $A$ noetherian, if `APClass` holds for every $B^h$, then `XDescentRefineHyp` holds for $O^{sh}$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.P1Proper.StrictDescent.exists_descent_Bh` and `WeilConjectures.P1Proper.StrictDescent.exists_residue_refine` (imported as statements).
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0A04), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
import Theorems.hex_b1.hex_ae.Thm_WeilConjectures_P1Proper_StrictDescent_exists_descent_Bh
import Theorems.hex_dd.hex_83.Thm_WeilConjectures_P1Proper_StrictDescent_exists_residue_refine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent-refinement from the approximation property of the neighbourhoods -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

theorem xDescentRefineHyp_OSh_of [IsNoetherianRing A] (hAP : ∀ N : ANbhd s, APClass N.Bh) :
    XDescentRefineHyp (OSh s) := by
  intro X f hf
  obtain ⟨N, X', f', hf', a, sq⟩ := WeilConjectures.P1Proper.StrictDescent.exists_descent_Bh X f
  exact ⟨N.Bh, inferInstance, inferInstance, hAP N, N.toOShh.toRingHom,
    inferInstance, fun C _ _ _ τ hτ ↦ WeilConjectures.P1Proper.StrictDescent.exists_residue_refine hAP N C τ hτ, X', f', hf', a, sq⟩

end WeilConjectures.P1Proper.StrictDescent


