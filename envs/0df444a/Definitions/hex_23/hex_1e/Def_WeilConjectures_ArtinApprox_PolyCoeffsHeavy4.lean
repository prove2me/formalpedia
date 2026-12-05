-- Prove2me | Definitions.hex_23.hex_1e.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy4
-- name    : WeilConjectures_ArtinApprox_PolyCoeffsHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:54.704057+00:00
-- url     : https://prove2.me/theorems/231e8309-684f-5b30-becd-281e367b32d7
-- title:
--   From base coefficients to the approximation property of a henselization
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves: for a maximal ideal $I$ of $A$, `APIdealBaseCoeffs A A^h` implies `APIdeal A^h 𝔪`; and `APIdealPolyCoeffs K n` implies `APIdeal K⟨x⟩ 𝔪`.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Definitions.hex_fd.hex_54.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy1
import Definitions.hex_9d.hex_bc.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From base coefficients to the approximation property of a henselization -/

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

section PairHenselization

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem apIdeal_pairHenselization_of_baseCoeffs [I.IsMaximal]
    (h : APIdealBaseCoeffs A (pairHenselization I)) :
    APIdeal (pairHenselization I) (maximalIdeal (pairHenselization I)) :=
  apIdeal_of_apIdealBaseCoeffs (B := fun j : PairNbhd I ↦ ((pairAlg I).obj j : Type u))
    (fun j ↦ (colimit.ι (pairAlg I) j).hom) (pairHenselization_exists_fin I) h

end PairHenselization

section AlgPS

variable {K : Type u} [Field K] {n : ℕ}

theorem apIdeal_of_apIdealPolyCoeffs (h : APIdealPolyCoeffs K n) :
    APIdeal (AlgPS K n) (maximalIdeal (AlgPS K n)) :=
  apIdeal_pairHenselization_of_baseCoeffs (idealOfVars (Fin n) K)
    (apIdealPolyCoeffs_iff_baseCoeffs.mp h)

end AlgPS

end WeilConjectures.ArtinApprox


