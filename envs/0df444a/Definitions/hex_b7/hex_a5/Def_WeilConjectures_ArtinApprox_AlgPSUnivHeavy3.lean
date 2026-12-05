-- Prove2me | Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
-- name    : WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:31.523955+00:00
-- url     : https://prove2.me/theorems/b7a55701-16ed-5e55-be57-01b5c6619977
-- title:
--   The henselization along a maximal ideal is henselian local
-- statement:
--   For a maximal ideal $I$ of $A$, the file registers the instance: the henselization of $(A,I)$ is a henselian local ring.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.maximalIdeal_pairHenselization` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 0AGU), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization along a maximal ideal is henselian local -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Local

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The henselization along a maximal ideal is henselian local. Registered as an instance. -/
instance henselianLocalRing_pairHenselization [I.IsMaximal] :
    HenselianLocalRing (pairHenselization I) := by
  have : HenselianRing (pairHenselization I) (maximalIdeal (pairHenselization I)) := by
    rw [maximalIdeal_pairHenselization]; infer_instance
  exact henselianLocalRing_of_henselianRing _

end Local

end WeilConjectures.ArtinApprox


