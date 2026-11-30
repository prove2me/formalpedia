-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.gs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:30:30.006308+00:00
-- url     : https://prove2.me/submissions/2a355675-3edb-4044-9491-77f428083058

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Theorems.hex_ce.hex_dd.Thm_DiscreteGroups_sglob_DzPin_addChar_apply_eq_pow
import Theorems.hex_ec.hex_4b.Thm_DiscreteGroups_sglob_DzPin_sum_units_eq
import Theorems.hex_ab.hex_b0.Thm_DiscreteGroups_sglob_Stick_psi_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {g : ℕ} [Fact g.Prime] (ψ₀ : AddChar (ZMod g) Circle) {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod g) K] {A : Type*} [CommRing A] (Φ : A →+* ℂ) (ω : MulChar K A)
    (ζ : A) (hζ : ζ ^ g = 1) (hΦζ : Φ ζ = ((ψ₀ 1 : Circle) : ℂ)) (η : Kˣ →* ℂˣ) (a : ℕ)
    (hη : ∀ z : Kˣ, ((η z : ℂˣ) : ℂ) = Φ (ω z) ^ a) :
    (∑ᶠ z : Kˣ, (((η⁻¹) z : ℂˣ) : ℂ) * ((ψ₀ (Algebra.trace (ZMod g) K (z : K)) : Circle) : ℂ)) =
      Φ (gaussSum (ω ^ a)⁻¹ (Stick.psi g K ζ hζ)) := by
  classical
  rw [finsum_eq_sum_of_fintype, gaussSum, map_sum]
  rw [← sum_units_eq (fun x => Φ ((ω ^ a)⁻¹ x * Stick.psi g K ζ hζ x))
    (by rw [MulChar.map_zero, zero_mul, map_zero])]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, Stick.psi_apply, map_pow, hΦζ, ← addChar_apply_eq_pow, MulChar.inv_apply',
    ← Units.val_inv_eq_inv_val, MulChar.pow_apply_coe, map_pow, ← hη, MonoidHom.inv_apply,
    ← map_inv]
end DiscreteGroups.sglob.DzPin
