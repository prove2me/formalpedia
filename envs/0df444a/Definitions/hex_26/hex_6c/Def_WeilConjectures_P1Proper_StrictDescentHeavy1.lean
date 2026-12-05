-- Prove2me | Definitions.hex_26.hex_6c.Def_WeilConjectures_P1Proper_StrictDescentHeavy1
-- name    : WeilConjectures_P1Proper_StrictDescentHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:20.796809+00:00
-- url     : https://prove2.me/theorems/266c97fb-9072-58e6-92b1-0d20760d71d8
-- title:
--   Residue classes in the henselization of a neighbourhood
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. `resPt N₂ r`: the residue class in $\kappa(B_2^h)$ of an element $r$ of the étale algebra $R_2$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue classes in the henselization of a neighbourhood -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

/-- The residue class in `κ(B^h)` of an element of the étale algebra. -/
abbrev resPt (N₂ : ANbhd s) (r : N₂.R) : ResidueField N₂.Bh :=
  residue N₂.Bh (algebraMap N₂.B N₂.Bh (algebraMap N₂.R N₂.B r))

end WeilConjectures.P1Proper.StrictDescent


