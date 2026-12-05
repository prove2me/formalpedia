-- Prove2me | Definitions.hex_c8.hex_08.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy5
-- name    : WeilConjectures_ArtinApprox_PolyCoeffsHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:21.841736+00:00
-- url     : https://prove2.me/theorems/c808fc42-c07f-5b0b-82be-8e5997f411b2
-- title:
--   `T_K` gives approximation for $K\langle x\rangle$
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. The file proves: `T_K K n` implies `APIdeal K⟨x⟩ 𝔪` and `AP K⟨x⟩`.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_c7.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy5
import Definitions.hex_23.hex_1e.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy4
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # `T_K` gives approximation for $K\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u v w

section Morphisms

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [IsLocalRing R] [Algebra A R]


end Morphisms

section Main

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R] [Algebra A R]


variable {ι : Type w} {B : ι → Type u} [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Algebra.Etale A (B j)] (φ : ∀ j, B j →ₐ[A] R)

variable {φ}

end Main

section AlgPS

variable {K : Type u} [Field K] {n : ℕ}

theorem apIdeal_algPS_of_T_K (h : T_K K n) : APIdeal (AlgPS K n) (maximalIdeal (AlgPS K n)) :=
  apIdeal_of_apIdealPolyCoeffs (apIdealPolyCoeffs_of_T_K h)

theorem ap_algPS_of_T_K (h : T_K K n) : AP (AlgPS K n) :=
  apIdeal_algPS_of_T_K h

end AlgPS

end WeilConjectures.ArtinApprox


