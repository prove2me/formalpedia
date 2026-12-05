-- Prove2me | Definitions.hex_8f.hex_89.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy1
-- name    : WeilConjectures_ArtinApprox_ReductionPointHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:13.838583+00:00
-- url     : https://prove2.me/theorems/8f89e7a7-68f0-5546-b85c-1154deebf29a
-- title:
--   The residue map of the henselization at a closed point
-- statement:
--   In the same situation, `rho0`: $K[x]\to L^h/\mathfrak m_{L^h}$ is the residue map.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The residue map of the henselization at a closed point -/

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

local notation "Loc" => Localization.AtPrime 𝔪

local notation "Lh" => pairHenselization (maximalIdeal (Localization.AtPrime 𝔪))


/-- The residue map `K[x] → L^h ⧸ 𝔪`. -/
def rho0 : MvPolynomial (Fin n) K →+* Lh ⧸ maximalIdeal Lh :=
  (Ideal.Quotient.mk _).comp ((algebraMap Loc Lh).comp (algebraMap _ Loc))

variable {𝔪} (hker : RingHom.ker θ = 𝔪)

variable (hθ : Function.Surjective θ)

variable [Algebra.Etale K K₁]

end Point

end WeilConjectures.ArtinApprox


