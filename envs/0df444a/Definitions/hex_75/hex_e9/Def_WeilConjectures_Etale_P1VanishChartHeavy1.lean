-- Prove2me | Definitions.hex_75.hex_e9.Def_WeilConjectures_Etale_P1VanishChartHeavy1
-- name    : WeilConjectures_Etale_P1VanishChartHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:58.702983+00:00
-- url     : https://prove2.me/theorems/75e9e3e8-f005-56d9-8e72-752cf1e033c6
-- title:
--   Pullback of an acyclic sheaf to the henselization of a chart has no higher cohomology
-- statement:
--   For an étale $u:\operatorname{Spec}B\to X$, an ideal $K$ of $B$ and an acyclic sheaf $J$ on $X_{ét}$, the pullback of $J$ to $\operatorname{Spec}B^h$ has vanishing higher cohomology (`vanish_henselization`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective
import Definitions.hex_a1.hex_c2.Def_WeilConjectures_Etale_P1VanishChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of an acyclic sheaf to the henselization of a chart has no higher cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open Henselization

section Henselization

variable {X : Scheme.{u}} {B : Type u} [CommRing B] (K : Ideal B)
  (u : Spec (CommRingCat.of B) ⟶ X) [Etale u]

variable {K u}

theorem vanish_henselization {J : SmallEtaleAbelianSheaf X} (hJ : Acyclic J) :
    Vanish _ ((smallEtalePullback (chartToBase K u)).obj J) := by
  refine vanish_of_iso ((CohPb.pstarIso (chartToBase K u)).app J) fun q ↦ ?_
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  have key : ∀ z : Ext (freeSheaf (Scheme.smallEtaleTopology (chartCone K u).pt)
      (ProLim.topEt (chartCone K u).pt)) ((pstar (chartToBase K u)).obj J) (q + 1), z = 0 := by
    intro z
    obtain ⟨j, x, rfl⟩ := WeilConjectures.Etale.ProLim.mu_surjective (isLimitChartCone K u) (chartToBase K u)
      (chartCone_π_comp K u) (q + 1) J z
    have := hJ ((chartSystem K u).obj j) q
    rw [Subsingleton.elim x 0, map_zero]
  exact (key z₁).trans (key z₂).symm

end Henselization

end WeilConjectures.Etale.P1Vanish


