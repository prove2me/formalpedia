-- Prove2me | Definitions.hex_0c.hex_95.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy2
-- name    : WeilConjectures_P1Proper_StrictDescentLevelHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:17.725446+00:00
-- url     : https://prove2.me/theorems/0c95f5c6-4690-5a1b-b1d0-735918ad696e
-- title:
--   Compatibility of the maps between henselized neighbourhoods
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. The file proves that `hMap` is compatible with the maps to $O^{sh}$, and registers that it is local.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.pairHenselization_algHom_ext` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
import Definitions.hex_93.hex_e1.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatibility of the maps between henselized neighbourhoods -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

attribute [instance] ANbhd.etale

namespace ANbhd

variable {s} (N : ANbhd s)

variable {N} {N₂ : ANbhd s}

lemma toOShh_comp_hMap (b : Hom N₂ N) :
    N₂.toOShh.toRingHom.comp (hMap b) = N.toOShh.toRingHom := by
  let F : N.Bh →ₐ[N.B] OSh s :=
    { N₂.toOShh.toRingHom.comp (hMap b) with
      commutes' := fun x ↦ by
        change N₂.toOShh (hMap b (algebraMap N.B N.Bh x)) = N.toOSh x
        rw [hMap_algebraMap, toOShh_algebraMap, ← toOSh_comp_locMap b]
        rfl }
  have := WeilConjectures.ArtinApprox.pairHenselization_algHom_ext N.map_maximalIdeal_le F N.toOShh
  exact congrArg AlgHom.toRingHom this

/-- The map of henselizations is local. Registered as an instance. -/
instance isLocalHom_hMap (b : Hom N₂ N) : IsLocalHom (hMap b) := by
  have h : N₂.toOShh.toRingHom.comp (hMap b) = N.toOShh.toRingHom := toOShh_comp_hMap b
  haveI : IsLocalHom (N₂.toOShh.toRingHom.comp (hMap b)) := by rw [h]; infer_instance
  exact isLocalHom_of_comp _ N₂.toOShh.toRingHom

variable (N) (K : Type) [Field K] [Algebra K A]

variable [Algebra.FiniteType K A]

end ANbhd

end WeilConjectures.P1Proper.StrictDescent


