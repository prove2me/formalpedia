-- Prove2me | Definitions.hex_94.hex_66.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy2
-- name    : WeilConjectures_P1Proper_StrictDescentAllHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:46.187997+00:00
-- url     : https://prove2.me/theorems/94669da4-e4c5-57c4-bf1e-5ee8250dc2a9
-- title:
--   The descent-refinement hypothesis for strict henselizations
-- statement:
--   `XDescentRefineHyp A` says: every proper $X$ over $A$ is the base change, along a local map $\varphi:A'\to A$ with `APClass A'`, of a proper $X'$ over $A'$, and for every finitely generated $\kappa(A')$-algebra $C$ with a map $\tau:C\to\kappa(A)$ over $\kappa(\varphi)$ there is a factorization $A'\to A_2\to A$ by local maps with `APClass A₂` such that $\tau$ factors through $\kappa(A_2)$. For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. For $A$ of finite type over a perfect field, `XDescentRefineHyp` holds for $O^{sh}$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 13.3 (tag 0A0P), p. 34. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0A04), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_50.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy1
import Definitions.hex_2a.hex_e2.Def_WeilConjectures_P1Proper_StrictDescentHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The descent-refinement hypothesis for strict henselizations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

theorem xDescentRefineHyp_OSh_all (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] : XDescentRefineHyp (OSh s) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  exact xDescentRefineHyp_OSh_of fun N ↦ N.apClass_Bh_all K

end WeilConjectures.P1Proper.StrictDescent


