-- Prove2me | Definitions.hex_76.hex_82.Def_WeilConjectures_ArtinApprox_ReductionCauchyHeavy1
-- name    : WeilConjectures_ArtinApprox_ReductionCauchyHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:43.879622+00:00
-- url     : https://prove2.me/theorems/7682725a-2ccb-559d-90cb-b86e2a6a50f0
-- title:
--   Approximation passes to quotients
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. The file proves: if $A$ is noetherian local with `AP A`, then `AP (A/J)` for every ideal $J$ with $A/J$ local.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.APCauchy.quotient` (imported as a statement).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 51.2 (tag 00IN), Artin–Rees, p. 121. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_79.hex_e7.Thm_WeilConjectures_ArtinApprox_APCauchy_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation passes to quotients -/

noncomputable section

open MvPolynomial IsLocalRing

namespace WeilConjectures.ArtinApprox

universe u v w

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

theorem AP.quotient [IsNoetherianRing A] (J : Ideal A) [IsLocalRing (A ⧸ J)] (h : AP A) :
    AP (A ⧸ J) := by
  refine AP.of_apCauchy ?_
  rw [maximalIdeal_quotient]
  exact (h.apCauchy).quotient J

end Local

end WeilConjectures.ArtinApprox


