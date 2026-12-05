-- Prove2me | Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint
-- name    : WeilConjectures_ArtinApprox_ReductionPoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:14:20.668588+00:00
-- url     : https://prove2.me/theorems/6376230b-2940-5277-bcf1-2518341b915d
-- title:
--   Recentring at a closed point
-- statement:
--   For a maximal ideal $\mathfrak m$ of $K[x_1,\dots,x_n]$ and a surjection $\theta:K[x]\to K_1$ with kernel $\mathfrak m$, the file introduces `shiftHom θ`: $K[x]\to K_1[x]$, $x_i\mapsto x_i+\theta(x_i)$, `psi0`: the composite with $K_1[x]\to K_1\langle x\rangle$, and `algebraKLh`: the $K$-algebra structure on the henselization $L^h$ of $K[x]_{\mathfrak m}$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS
import Definitions.hex_4b.hex_3c.Def_WeilConjectures_ArtinApprox_ReductionHensel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Recentring at a closed point -/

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

local notation "A₁" => AlgPS K₁ n

/-- The substitution `x_i ↦ x_i + θ(x_i)`, `K[x] → K₁[x]`. -/
def shiftHom : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K₁ :=
  aeval fun i ↦ X i + C (θ (X i))

omit [𝔪.IsMaximal] in

theorem constantCoeff_shiftHom (p : MvPolynomial (Fin n) K) :
    constantCoeff (shiftHom θ p) = θ p := by
  have h : (constantCoeff : MvPolynomial (Fin n) K₁ →+* K₁).comp (shiftHom θ).toRingHom =
      θ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, shiftHom,
        aeval_C, MvPolynomial.algebraMap_apply, constantCoeff_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · simp [shiftHom]
  exact RingHom.congr_fun h p

/-- The map `K[x] → K₁⟨x⟩` through `shiftHom`. -/
def psi0 : MvPolynomial (Fin n) K →+* A₁ :=
  (algebraMap (MvPolynomial (Fin n) K₁) A₁).comp (shiftHom θ).toRingHom

/-- The `K`-algebra structure on the henselization of `K[x]_𝔪`. -/
abbrev algebraKLh : Algebra K Lh := ((algebraMap Loc Lh).comp (algebraMap K Loc)).toAlgebra

variable {𝔪} (hker : RingHom.ker θ = 𝔪)

variable (hθ : Function.Surjective θ)

variable [Algebra.Etale K K₁]

end Point

end WeilConjectures.ArtinApprox


