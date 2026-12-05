-- Prove2me | Definitions.hex_26.hex_74.Def_WeilConjectures_ArtinApprox_AlgPSHeavy5
-- name    : WeilConjectures_ArtinApprox_AlgPSHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:55.082906+00:00
-- url     : https://prove2.me/theorems/2674face-c7fe-522f-b17f-8eac014ca431
-- title:
--   $K\langle x\rangle\to K[[x]]$ is injective
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves that $\iota$ is injective and introduces `equivImage`: the $K$-algebra isomorphism from $K\langle x\rangle$ onto its image in $K[[x]]$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.mem_maximalIdeal_pow_of_toMvPowerSeries_mem` (imported as a statement).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 51.4 (tag 00IP), Krull's intersection theorem, p. 121. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_29.hex_25.Thm_WeilConjectures_ArtinApprox_mem_maximalIdeal_pow_of_toMvPowerSeries_mem
import Definitions.hex_25.hex_4a.Def_WeilConjectures_ArtinApprox_AlgPSHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $K\langle x\rangle\to K[[x]]$ is injective -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries K n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (AlgPS K n))
    (maximalIdeal.isMaximal (AlgPS K n)).ne_top
  rw [← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
  intro k
  refine mem_maximalIdeal_pow_of_toMvPowerSeries_mem K n ?_
  rw [ha]
  exact Ideal.zero_mem _

/-- The `K`-algebra isomorphism from `K⟨x⟩` onto its image in `K[[x]]`. -/
def equivImage : AlgPS K n ≃ₐ[K] algPSImage K n :=
  AlgEquiv.ofInjective _ (toMvPowerSeries_injective K n)

theorem coe_equivImage (a : AlgPS K n) :
    (equivImage K n a : MvPowerSeries (Fin n) K) = toMvPowerSeries K n a := rfl

end AlgPS

end WeilConjectures.ArtinApprox


