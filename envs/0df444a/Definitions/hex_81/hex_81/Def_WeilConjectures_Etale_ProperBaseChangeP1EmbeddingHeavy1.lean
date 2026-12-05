-- Prove2me | Definitions.hex_81.hex_81.Def_WeilConjectures_Etale_ProperBaseChangeP1EmbeddingHeavy1
-- name    : WeilConjectures_Etale_ProperBaseChangeP1EmbeddingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:53:45.823397+00:00
-- url     : https://prove2.me/theorems/8181c3e7-0b04-584a-a675-fcaf4afabd4b
-- title:
--   Constructible torsion sheaves on $\mathbb P^1_A$ embed into finite pushforwards
-- statement:
--   For a noetherian ring $A$, every constructible torsion sheaf on $\mathbb P^1_A$ embeds into a finite sum of finite pushforwards of constant sheaves (`finitePushforwardEmbeddingP1Hyp`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 74.3 (tag 09Z6): on a Noetherian scheme every constructible abelian sheaf injects into a finite product of $f_{i*}\underline{M_i}$ with $f_i$ finite and $M_i$ finite, p. 129. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_c0.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy2
import Definitions.hex_2a.hex_99.Def_WeilConjectures_Etale_ProperBaseChangeP1Embedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion sheaves on $\mathbb P^1_A$ embed into finite pushforwards -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

variable {X : Scheme.{u}}

theorem finitePushforwardEmbeddingP1Hyp (A : Type u) [CommRing A] [IsNoetherianRing A] : FinitePushforwardEmbeddingP1Hyp A :=
  fun G hG ↦ embedsFin_of_G (EmbedGlobal.embedsInFinitePushforwardsG_projLine A G hG)

end WeilConjectures.Etale.ProperBaseChangeP1


