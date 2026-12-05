-- Prove2me | Definitions.hex_27.hex_1b.Def_WeilConjectures_ArtinApprox_MainAlgPSHeavy
-- name    : WeilConjectures_ArtinApprox_MainAlgPSHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:13:04.123151+00:00
-- url     : https://prove2.me/theorems/271b215b-040b-5687-8238-c611ce2aee40
-- title:
--   Artin approximation for $K\langle x\rangle$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. The file proves `AP (AlgPS K n)`: algebraic power series over a field have the approximation property.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_72.Def_WeilConjectures_ArtinApprox_InductionHeavy
import Definitions.hex_c8.hex_08.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy5

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Artin approximation for $K\langle x\rangle$ -/

universe u

namespace WeilConjectures.ArtinApprox

variable (K : Type u) [Field K] (n : ℕ)

theorem ap_algPS : AP (AlgPS K n) := ap_algPS_of_T_K (Induction.t_K n)

end WeilConjectures.ArtinApprox


