-- Prove2me | Definitions.hex_2a.hex_99.Def_WeilConjectures_Etale_ProperBaseChangeP1Embedding
-- name    : WeilConjectures_Etale_ProperBaseChangeP1Embedding
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:25.49823+00:00
-- url     : https://prove2.me/theorems/2a991b79-af84-5454-9f12-227424f8b48f
-- title:
--   Two formulations of embedding into finite pushforwards agree
-- statement:
--   For a scheme $X$, if $F$ embeds into a finite sum of pushforwards of finite constant sheaves along finite morphisms in the sense of general schemes, it does so in the sense used for proper base change (`embedsFin_of_G`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_2c.Def_WeilConjectures_Etale_FinitePushforwardEmbedding
import Definitions.hex_f8.hex_76.Def_WeilConjectures_Etale_ProperBaseChangeP1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two formulations of embedding into finite pushforwards agree -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine

variable {X : Scheme.{u}}

lemma embedsFin_of_G {F : SmallEtaleAbelianSheaf X}
    (h : EmbedGlobal.EmbedsInFinitePushforwardsG F) : EmbedsFin F := by
  obtain ⟨n, d, φ, hφ, -⟩ := h
  exact ⟨n, fun l ↦ ⟨(d l).Y, (d l).f, (d l).M⟩, φ, hφ⟩

end WeilConjectures.Etale.ProperBaseChangeP1


