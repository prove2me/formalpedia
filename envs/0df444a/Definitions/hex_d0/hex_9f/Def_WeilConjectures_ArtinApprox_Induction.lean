-- Prove2me | Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction
-- name    : WeilConjectures_ArtinApprox_Induction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:41.089164+00:00
-- url     : https://prove2.me/theorems/d09faf94-28e0-5c4e-af3c-30f6367551d7
-- title:
--   The base case of the induction
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. The file proves `T_K' K 0`.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.1 and its proof by induction on n, p. 15–17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base case of the induction -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Induction

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

theorem T_K'_zero : T_K' K 0 := by
  intro R _ _ _ m r f ŷ hf c
  have hmem : ∀ φ : MvPowerSeries (Fin 0) K, φ ∈ R := by
    intro φ
    have : φ = algebraMap K _ (MvPowerSeries.constantCoeff φ) := by
      ext d
      rw [Subsingleton.elim d 0, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [this]
    exact R.algebraMap_mem _
  refine ⟨fun j ↦ ⟨ŷ j, hmem _⟩, fun i ↦ hf i, fun j ↦ ?_⟩
  rw [sub_self]
  exact Ideal.zero_mem _

attribute [local instance] ChainRule.isDomain_mvPowerSeries

end WeilConjectures.ArtinApprox.Induction


