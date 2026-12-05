-- Prove2me | Definitions.hex_ef.hex_8f.Def_WeilConjectures_P1Proper_StrictDescentHeavy2
-- name    : WeilConjectures_P1Proper_StrictDescentHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:01.548168+00:00
-- url     : https://prove2.me/theorems/ef8faaaa-3b7d-53d0-86e4-a44bb9247a81
-- title:
--   Residue classes are compatible with the strict henselization
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. The residue class of $r$ in $\kappa(B^h)$ maps to the residue class of its image in $O^{sh}$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_26.hex_6c.Def_WeilConjectures_P1Proper_StrictDescentHeavy1
import Definitions.hex_93.hex_e1.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue classes are compatible with the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

lemma map_resPt (N₂ : ANbhd s) (r : N₂.R) :
    ResidueField.map N₂.toOShh.toRingHom (resPt N₂ r) = residue (OSh s) (N₂.ι r) := by
  rw [ResidueField.map_residue]
  congr 1
  change N₂.toOShh (algebraMap N₂.B N₂.Bh _) = _
  rw [ANbhd.toOShh_algebraMap, ANbhd.toOSh_algebraMap]

end WeilConjectures.P1Proper.StrictDescent


