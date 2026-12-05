-- Prove2me | Definitions.hex_72.hex_1b.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy2
-- name    : WeilConjectures_ArtinApprox_AlgPSCompletionHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:46.175122+00:00
-- url     : https://prove2.me/theorems/721bd88c-6d0b-55d0-9f36-ac79be407e92
-- title:
--   Preimages of $(x)^k$ in $K\langle x\rangle$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves that the preimage of $(x)^k$ under $\iota$ is contained in $\mathfrak m^k$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.mem_maximalIdeal_pow_of_toMvPowerSeries_mem` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_29.hex_25.Thm_WeilConjectures_ArtinApprox_mem_maximalIdeal_pow_of_toMvPowerSeries_mem
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Preimages of $(x)^k$ in $K\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

variable (K : Type u) [Field K] (n : ℕ)

theorem comap_pow_le (k : ℕ) :
    (spanX K n ^ k).comap (toMvPowerSeries K n : AlgPS K n →+* MvPowerSeries (Fin n) K) ≤
      maximalIdeal (AlgPS K n) ^ k :=
  fun _ ha ↦ mem_maximalIdeal_pow_of_toMvPowerSeries_mem K n ha

variable {K n}

end WeilConjectures.ArtinApprox


