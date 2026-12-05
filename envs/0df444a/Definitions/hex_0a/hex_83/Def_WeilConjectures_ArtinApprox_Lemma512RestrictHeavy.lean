-- Prove2me | Definitions.hex_0a.hex_83.Def_WeilConjectures_ArtinApprox_Lemma512RestrictHeavy
-- name    : WeilConjectures_ArtinApprox_Lemma512RestrictHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:35.345038+00:00
-- url     : https://prove2.me/theorems/0a831f72-2dca-5f2c-8492-cb77f35b52ce
-- title:
--   The restriction of a henselian subalgebra is local
-- statement:
--   Let $R\subseteq K[[x_0,\dots,x_n]]$ be a henselian local $K$-subalgebra containing the $x_i$ whose maximal ideal consists of the series with zero constant term. The file proves that `restrictSub R` is a local ring whose maximal ideal consists of the series with zero constant term.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Lemma512.isUnit_restrictSub_iff` (imported as a statement).
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_74.hex_78.Thm_WeilConjectures_ArtinApprox_Lemma512_isUnit_restrictSub_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The restriction of a henselian subalgebra is local -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open MvPowerSeries IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K] {n : ℕ}

section Local

variable {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)} [hR : HenselianLocalRing R]

theorem isLocalRing_restrictSub
    (hmax : ∀ x : R, x ∈ @maximalIdeal R _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0) :
    IsLocalRing (restrictSub R) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rw [isUnit_restrictSub_iff hmax, isUnit_restrictSub_iff hmax]
  by_cases h : constantCoeff (a : MvPowerSeries (Fin n) K) = 0
  · right
    rw [Subalgebra.coe_sub, OneMemClass.coe_one, map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl h

theorem mem_maximalIdeal_restrictSub_iff
    (hmax : ∀ x : R, x ∈ @maximalIdeal R _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    (a : restrictSub R) :
    a ∈ @maximalIdeal (restrictSub R) _ (isLocalRing_restrictSub hmax) ↔
      constantCoeff (a : MvPowerSeries (Fin n) K) = 0 := by
  rw [@mem_maximalIdeal _ _ (isLocalRing_restrictSub hmax), mem_nonunits_iff,
    isUnit_restrictSub_iff hmax, not_not]

end Local

end WeilConjectures.ArtinApprox.Lemma512


