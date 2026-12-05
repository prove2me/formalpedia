-- Prove2me | Definitions.hex_29.hex_56.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy3
-- name    : WeilConjectures_ArtinApprox_ReductionPointHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:17.939059+00:00
-- url     : https://prove2.me/theorems/2956486c-1bd5-53d6-a25a-12b23686fd11
-- title:
--   $L^h\cong K_1\langle x\rangle$
-- statement:
--   In the same situation, `pointEquiv`: the ring isomorphism between the henselization $L^h$ of $K[x]_{\mathfrak m}$ and $K_1\langle x\rangle$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Section 6, the case of a ground field, p. 51 (Numdam PDF p. 30). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy1
import Definitions.hex_95.hex_ca.Def_WeilConjectures_ArtinApprox_ReductionHenselHeavy2
import Definitions.hex_43.hex_ce.Def_WeilConjectures_ArtinApprox_ReductionPointHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $L^h\cong K_1\langle x\rangle$ -/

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

theorem liftLocA_comp_gA : (liftLocA θ hker).comp (gA θ hker hθ) = RingHom.id A₁ := by
  have hφ : (liftLocA θ hker).comp (phiK₁ θ hker hθ) = algebraMap (MvPolynomial (Fin n) K₁) A₁ := by
    refine MvPolynomial.ringHom_ext (fun t ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, phiK₁, eval₂Hom_C, RingHom.coe_coe, liftLocA_sec]
      rfl
    · rw [RingHom.comp_apply, phiK₁, eval₂Hom_X', map_sub, liftLocA_algebraMap,
        psiLoc_algebraMap, liftLocA_sec]
      simp only [psi0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, shiftHom,
        aeval_X, map_add]
      exact add_sub_cancel_right _ _
  let Φ : A₁ →ₐ[MvPolynomial (Fin n) K₁] A₁ :=
    { (liftLocA θ hker).comp (gA θ hker hθ) with
      commutes' := fun q ↦ by
        change liftLocA θ hker (gA θ hker hθ (algebraMap _ A₁ q)) = _
        rw [gA_algebraMap, ← RingHom.comp_apply, hφ] }
  have := AlgPS.algHom_ext (maximalIdeal_algPS K₁ n).ge Φ (AlgHom.id _ _)
  exact RingHom.ext fun x ↦ AlgHom.congr_fun this x

/-- The ring isomorphism between the henselization of `K[x]_𝔪` and `K₁⟨x⟩`. -/
def pointEquiv : Lh ≃+* A₁ :=
  letI := algebraLocA θ hker
  pairHenselizationEquivOfRetraction (map_maximalIdeal_le_A θ hker) (gA θ hker hθ)
    (gA_comp_psiLoc θ hker hθ) (liftLocA_comp_gA θ hker hθ)

end Point

end WeilConjectures.ArtinApprox


