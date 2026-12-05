-- Prove2me | Definitions.hex_9d.hex_bc.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy3
-- name    : WeilConjectures_ArtinApprox_PolyCoeffsHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:43.443379+00:00
-- url     : https://prove2.me/theorems/9dbcd7df-ea63-5654-9338-6528aa7c336a
-- title:
--   Two formulations of approximation for $K\langle x\rangle$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves: `APIdealPolyCoeffs K n` is equivalent to `APIdealBaseCoeffs K[x] K⟨x⟩`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ce.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy3
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two formulations of approximation for $K\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u v w

section BaseCoeffs

variable (A : Type u) [CommRing A] (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]

variable {A R}

theorem apIdealPolyCoeffs_iff_baseCoeffs {K : Type u} [Field K] {n : ℕ} :
    APIdealPolyCoeffs K n ↔ APIdealBaseCoeffs (MvPolynomial (Fin n) K) (AlgPS K n) :=
  Iff.rfl

end BaseCoeffs

section Morphisms

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [IsLocalRing R] [Algebra A R]


end Morphisms

section Main

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R] [Algebra A R]


variable {ι : Type w} {B : ι → Type u} [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Algebra.Etale A (B j)] (φ : ∀ j, B j →ₐ[A] R)

variable {φ}

end Main

end WeilConjectures.ArtinApprox


