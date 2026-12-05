-- Prove2me | Definitions.hex_17.hex_35.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy1
-- name    : WeilConjectures_ArtinApprox_AlgPSUnivHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:39.381768+00:00
-- url     : https://prove2.me/theorems/1735874f-339a-540e-9cb1-45fa53aa8756
-- title:
--   Henselian local rings are stable under isomorphism
-- statement:
--   The file proves: a ring isomorphic to a henselian local ring is henselian local.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.Henselization.henselianRing_of_ringEquiv` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_98.hex_37.Thm_WeilConjectures_Etale_Henselization_henselianRing_of_ringEquiv
import Definitions.hex_4f.hex_76.Def_WeilConjectures_ArtinApprox_AlgPSUniv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Henselian local rings are stable under isomorphism -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  have : Nontrivial S := e.symm.toEquiv.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have h : (maximalIdeal R).map e = maximalIdeal S :=
    eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  have : HenselianRing S (maximalIdeal S) := h ▸ henselianRing_of_ringEquiv e
  exact henselianLocalRing_of_henselianRing S

end WeilConjectures.ArtinApprox


