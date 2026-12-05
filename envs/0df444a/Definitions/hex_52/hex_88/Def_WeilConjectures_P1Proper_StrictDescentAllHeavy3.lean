-- Prove2me | Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
-- name    : WeilConjectures_P1Proper_StrictDescentAllHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:32:24.041503+00:00
-- url     : https://prove2.me/theorems/5288b459-9215-58a5-b35a-177e979746af
-- title:
--   Extension of finite étale covers over strict henselizations
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. For $A$ of finite type over a perfect field, `ESurj0A48` holds for $O^{sh}$ at every geometric point.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_f3.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy2
import Definitions.hex_94.hex_66.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension of finite étale covers over strict henselizations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

theorem esurj0A48_OSh_all (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] : ESurj0A48 (OSh s) :=
  esurj0A48_OSh' s (xDescentRefineHyp_OSh_all K)

end WeilConjectures.P1Proper.StrictDescent


