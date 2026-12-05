-- Prove2me | Definitions.hex_79.hex_a5.Def_WeilConjectures_ArtinApprox_ReductionMainHeavy
-- name    : WeilConjectures_ArtinApprox_ReductionMainHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:47.726283+00:00
-- url     : https://prove2.me/theorems/79a55a43-87f5-59e4-9b7b-2026750d2231
-- title:
--   Reduction to algebraic power series at a closed point
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves: let $\mathfrak m$ be a maximal ideal of $K[x]$ with $K[x]/\mathfrak m\cong K_1$ étale over $K$ (via a surjection $\theta$), and $B$ a local quotient of $K[x]_{\mathfrak m}$. If `AP K₁⟨x⟩`, then `AP B^h`.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_b9.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy3
import Definitions.hex_63.hex_8b.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy4
import Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reduction to algebraic power series at a closed point -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

variable {K : Type u} [Field K]

theorem AP.pairHenselization_of_presentation {n : ℕ} (𝔪 : Ideal (MvPolynomial (Fin n) K))
    [𝔪.IsMaximal] {K₁ : Type u} [Field K₁] [Algebra K K₁] [Algebra.Etale K K₁]
    (θ : MvPolynomial (Fin n) K →ₐ[K] K₁) (hker : RingHom.ker θ = 𝔪)
    (hθ : Function.Surjective θ) {B : Type u} [CommRing B] [IsLocalRing B]
    (π : Localization.AtPrime 𝔪 →+* B) (hπ : Function.Surjective π) (h : AP (AlgPS K₁ n)) :
    AP (pairHenselization (maximalIdeal B)) :=
  AP.pairHenselization_of_surjective hπ (AP.localization_of_algPS θ hker hθ h)

end WeilConjectures.ArtinApprox


