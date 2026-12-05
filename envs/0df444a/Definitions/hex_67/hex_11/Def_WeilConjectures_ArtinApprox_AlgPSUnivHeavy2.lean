-- Prove2me | Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
-- name    : WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:32.13153+00:00
-- url     : https://prove2.me/theorems/671125de-095f-556f-9533-17233756b1c2
-- title:
--   The henselization along a maximal ideal is local
-- statement:
--   For a maximal ideal $I$ of $A$, the file registers the instance: the henselization of $(A,I)$ is a local ring.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 0AGU), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Definitions.hex_4f.hex_76.Def_WeilConjectures_ArtinApprox_AlgPSUniv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization along a maximal ideal is local -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Local

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The henselization along a maximal ideal is local. Registered as an instance. -/
instance isLocalRing_pairHenselization [I.IsMaximal] : IsLocalRing (pairHenselization I) := by
  have hJ := isMaximal_map_pairHenselization I
  refine IsLocalRing.of_unique_max_ideal ⟨_, hJ, fun M hM ↦ ?_⟩
  have hjac := (henselianRing_pairHenselization I).jac
  exact (hJ.eq_of_le hM.ne_top (hjac.trans (sInf_le ⟨bot_le, hM⟩))).symm

end Local

end WeilConjectures.ArtinApprox


