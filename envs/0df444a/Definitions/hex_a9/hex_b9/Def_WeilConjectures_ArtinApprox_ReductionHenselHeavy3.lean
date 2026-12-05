-- Prove2me | Definitions.hex_a9.hex_b9.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy3
-- name    : WeilConjectures_ArtinApprox_ReductionHenselHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:13.08487+00:00
-- url     : https://prove2.me/theorems/a9b9b939-31ed-5f6e-8fd7-ae7f32f45af5
-- title:
--   Approximation passes to henselizations of quotients
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. The file proves: for $\pi:L\to B$ surjective with $L$ noetherian local, `AP L^h` implies `AP B^h`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization` (imported as a statement).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Definitions.hex_76.hex_82.Def_WeilConjectures_ArtinApprox_ReductionCauchyHeavy1
import Definitions.hex_95.hex_ca.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation passes to henselizations of quotients -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section QuotientHenselization

variable {L B : Type u} [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
variable {π : L →+* B} (hπ : Function.Surjective π)

local notation "Lh" => pairHenselization (maximalIdeal L)

local notation "Bh" => pairHenselization (maximalIdeal B)

include hπ in

theorem AP.pairHenselization_of_surjective [IsNoetherianRing L] (h : AP Lh) : AP Bh := by
  have : IsNoetherianRing Lh :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _
  have hQ : AP (Lh ⧸ kerMapH π) := AP.quotient _ h
  exact AP.of_ringEquiv (pairHenselizationQuotientEquiv hπ).symm hQ

end QuotientHenselization

end WeilConjectures.ArtinApprox


