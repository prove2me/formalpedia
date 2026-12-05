-- Prove2me | Definitions.hex_63.hex_8b.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy4
-- name    : WeilConjectures_ArtinApprox_ReductionPointHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:23.269869+00:00
-- url     : https://prove2.me/theorems/638b8bc6-62c1-55f2-af14-0f3e6f16c001
-- title:
--   Approximation for $L^h$ from $K_1\langle x\rangle$
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. The file proves: `AP K₁⟨x⟩` implies `AP L^h`.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_4a.Def_WeilConjectures_ArtinApprox_AlgPSHeavy2
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Definitions.hex_29.hex_56.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy3
import Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation for $L^h$ from $K_1\langle x\rangle$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Point

variable {K : Type u} [Field K] {n : ℕ} (𝔪 : Ideal (MvPolynomial (Fin n) K)) [𝔪.IsMaximal]
variable {K₁ : Type u} [Field K₁] [Algebra K K₁]
variable (θ : MvPolynomial (Fin n) K →ₐ[K] K₁)


local notation "Lh" => pairHenselization (maximalIdeal (Localization.AtPrime 𝔪))

local notation "A₁" => AlgPS K₁ n

variable {𝔪} (hker : RingHom.ker θ = 𝔪)

variable (hθ : Function.Surjective θ)

variable [Algebra.Etale K K₁]

include θ hker hθ in

theorem AP.localization_of_algPS (h : AP A₁) : AP Lh :=
  AP.of_ringEquiv (pointEquiv θ hker hθ).symm h

end Point

end WeilConjectures.ArtinApprox


