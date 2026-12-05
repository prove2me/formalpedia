-- Prove2me | Definitions.hex_fd.hex_54.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy1
-- name    : WeilConjectures_ArtinApprox_PolyCoeffsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:28:59.019157+00:00
-- url     : https://prove2.me/theorems/fd5497bd-d5e4-5437-bd58-a4749a6c3057
-- title:
--   From base coefficients to arbitrary coefficients
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. If $R$ is henselian local, covered by étale $A$-algebras $B_j$ (every finite family in $R$ comes from one $B_j$), and `APIdealBaseCoeffs A R` holds, then `APIdeal R 𝔪_R` holds.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.exists_approx_of_etale` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_23.hex_97.Thm_WeilConjectures_ArtinApprox_exists_approx_of_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From base coefficients to arbitrary coefficients -/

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

variable (φ) in

theorem apIdeal_of_apIdealBaseCoeffs
    (hcov : ∀ (l : ℕ) (s : Fin l → R), ∃ (j : ι) (b : Fin l → B j), ∀ k, φ j (b k) = s k)
    (hA : APIdealBaseCoeffs A R) : APIdeal R (maximalIdeal R) := by
  intro N r f ŷ hf c
  obtain ⟨j, g, hg⟩ := exists_map_eq_of_cover φ hcov f
  obtain ⟨y, hy, hyc⟩ := exists_approx_of_etale hA (φ j) g ŷ
    (fun i ↦ by rw [hg i]; exact hf i) c
  exact ⟨y, fun i ↦ by rw [← hg i]; exact hy i, hyc⟩

end Main

end WeilConjectures.ArtinApprox


