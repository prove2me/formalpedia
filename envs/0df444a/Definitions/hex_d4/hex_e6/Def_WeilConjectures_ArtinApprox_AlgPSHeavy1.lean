-- Prove2me | Definitions.hex_d4.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy1
-- name    : WeilConjectures_ArtinApprox_AlgPSHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:56:56.568668+00:00
-- url     : https://prove2.me/theorems/d4e639dd-4119-56ae-8e4b-d47d8278334f
-- title:
--   Uniqueness of maps out of $K\langle x\rangle$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves: two $K[x]$-algebra maps from $K\langle x\rangle$ to a henselian local $K[x]$-algebra sending $(x)$ into its maximal ideal are equal.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.pairHenselization_algHom_ext` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Uniqueness of maps out of $K\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section AlgPS

variable (K : Type u) [Field K] (n : ℕ)

variable {K n} in

theorem AlgPS.algHom_ext {R : Type u} [CommRing R] [Algebra (MvPolynomial (Fin n) K) R]
    [HenselianLocalRing R]
    (hR : (idealOfVars (Fin n) K).map (algebraMap (MvPolynomial (Fin n) K) R) ≤ maximalIdeal R)
    (ψ₁ ψ₂ : AlgPS K n →ₐ[MvPolynomial (Fin n) K] R) : ψ₁ = ψ₂ :=
  pairHenselization_algHom_ext hR ψ₁ ψ₂

end AlgPS

end WeilConjectures.ArtinApprox


