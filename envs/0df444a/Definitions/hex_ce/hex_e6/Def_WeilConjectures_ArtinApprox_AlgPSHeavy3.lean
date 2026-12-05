-- Prove2me | Definitions.hex_ce.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy3
-- name    : WeilConjectures_ArtinApprox_AlgPSHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:05.360557+00:00
-- url     : https://prove2.me/theorems/cee6370d-4d68-55ba-8bdf-13a3f451dcd3
-- title:
--   The completion of $K\langle x\rangle$ and approximation for systems over $K[x]$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file introduces `AlgPSCompletion K n`, the $\mathfrak m$-adic completion of $K\langle x\rangle$, and the proposition `APIdealPolyCoeffs K n`: every solution in `AlgPSCompletion K n` of a finite system of polynomial equations with coefficients in $K[x]$ is, for every $c$, congruent modulo $\mathfrak m^c$ to a solution in $K\langle x\rangle$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The completion of $K\langle x\rangle$ and approximation for systems over $K[x]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Coeffs

variable {K : Type u} [Field K] {n N : ℕ}

variable (K n)

/-- The `𝔪`-adic completion of `K⟨x⟩`. -/
abbrev AlgPSCompletion : Type u := AdicCompletion (maximalIdeal (AlgPS K n)) (AlgPS K n)

/-- Approximation in `K⟨x⟩` for polynomial systems with coefficients in `K[x]`. -/
def APIdealPolyCoeffs : Prop :=
  ∀ (N r : ℕ) (f : Fin r → MvPolynomial (Fin N) (MvPolynomial (Fin n) K))
    (ŷ : Fin N → AlgPSCompletion K n),
    (∀ i, aeval ŷ ((f i).map (algebraMap (MvPolynomial (Fin n) K) (AlgPS K n))) = 0) →
    ∀ c : ℕ, ∃ y : Fin N → AlgPS K n,
      (∀ i, aeval y ((f i).map (algebraMap (MvPolynomial (Fin n) K) (AlgPS K n))) = 0) ∧
      ∀ j, algebraMap (AlgPS K n) (AlgPSCompletion K n) (y j) - ŷ j ∈
        (maximalIdeal (AlgPS K n) ^ c).map (algebraMap (AlgPS K n) (AlgPSCompletion K n))

variable {K n}

end Coeffs

end WeilConjectures.ArtinApprox


