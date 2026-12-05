-- Prove2me | Definitions.hex_b2.hex_68.Def_WeilConjectures_Etale_ProperBaseChangeP1Heavy1
-- name    : WeilConjectures_Etale_ProperBaseChangeP1Heavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:47.188414+00:00
-- url     : https://prove2.me/theorems/b268cd72-26a9-596b-a89c-882780d2e4bb
-- title:
--   Locally constant functions on finite schemes over $\mathbb P^1$ and their closed fibres
-- statement:
--   Under the idempotent lifting hypothesis, pullback of locally constant functions along $Y\times_{\mathbb P^1_A}\mathbb P^1_{A/I}\to Y$ is bijective for every finite $Y\to\mathbb P^1_A$ (`lcRestrictionBijective_P1`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.3 (tag 0A3S): proper base change over a henselian local ring, p. 182. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_87.hex_98.Thm_WeilConjectures_Etale_ProperBaseChangeP1_bijective_lcComap_of_idemMap
import Definitions.hex_f8.hex_76.Def_WeilConjectures_Etale_ProperBaseChangeP1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions on finite schemes over $\mathbb P^1$ and their closed fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem lcRestrictionBijective_P1 (hIdem : IdempotentLiftingHyp A I) :
    LCRestrictionBijective (iP1 I) := by
  intro Y π hπ M
  have : CompactSpace ((pullback π (iP1 I) : Scheme.{u})) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd π (iP1 I))
  exact WeilConjectures.Etale.ProperBaseChangeP1.bijective_lcComap_of_idemMap _ (hIdem Y π hπ) M

end WeilConjectures.Etale.ProperBaseChangeP1


