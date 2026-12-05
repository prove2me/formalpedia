-- Prove2me | Definitions.hex_fb.hex_50.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy1
-- name    : WeilConjectures_P1Proper_StrictDescentAllHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:33.545701+00:00
-- url     : https://prove2.me/theorems/fb504a84-de31-50a5-ba06-303be114ad67
-- title:
--   Henselizations over a perfect field have the order-one approximation property
-- statement:
--   `APClass A'` says that $A'$ is a noetherian local ring with the order-one approximation property along its maximal ideal (Lean `AP₁Ideal`). For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. For a perfect field $K$ and a local ring $B$ essentially of finite type over $K$, `APClass` holds for the henselization of $B$; hence for every $B^h$ of an affine étale neighbourhood when $A$ is of finite type over $K$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization` and `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization` (imported as statements).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). Stacks Project, chapter Smoothing Ring Maps (chapter PDF compiled 2026-07-14), Theorem 13.1 (tag 07QY), p. 32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Definitions.hex_d4.hex_ce.Def_WeilConjectures_ArtinApprox_SepReductionHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Henselizations over a perfect field have the order-one approximation property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem apClass_pairHenselization_all (K : Type) [Field K] [PerfectField K] (B : Type)
    [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B] :
    APClass (pairHenselization (maximalIdeal B)) := by
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing K B
  refine ⟨WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _, ?_⟩
  have hAP := Sep.ap₁Ideal_pairHenselization_of_perfectField K B
  rwa [← WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization] at hAP

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

theorem ANbhd.apClass_Bh_all (N : ANbhd s) (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] : APClass N.Bh := by
  letI := N.algK K
  haveI := N.essFiniteType_K K
  exact apClass_pairHenselization_all K N.B

end WeilConjectures.P1Proper.StrictDescent


