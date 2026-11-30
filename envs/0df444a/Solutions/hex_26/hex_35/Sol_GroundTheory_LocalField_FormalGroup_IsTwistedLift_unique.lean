-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.IsTwistedLift.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:56.079978+00:00
-- url     : https://prove2.me/submissions/b296b169-6fc0-4521-8962-08026b816600

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Theorems.hex_a7.hex_37.Thm_GroundTheory_LocalField_FormalGroup_constantCoeff_eq_zero_of_two_le_order_sub
import Theorems.hex_86.hex_b3.Thm_GroundTheory_LocalField_FormalGroup_existsUnique_twisted
import Theorems.hex_3f.hex_16.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_linear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {B : Type*} [CommRing B] (σ : B →+* B) {ι : Type*}
variable [Finite ι] {u π : B} {f g : PowerSeries B}
  (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f = π)
  (hg0 : PowerSeries.constantCoeff g = 0) (hg1 : PowerSeries.coeff 1 g = u * π)
variable (hreg : ∀ x : B, π * x = 0 → x = 0)
  (hT : ∀ d : ℕ, 2 ≤ d → Function.Bijective (twistOp σ u π d))
  (hdiv : ∀ (φ : MvPowerSeries ι B) (e : ι →₀ ℕ), π ∣ coeff e (twistedDefect σ g f φ))
include hf0 hf1 hg0 hg1 hreg hT hdiv
namespace GroundTheory.LocalField.FormalGroup
namespace IsTwistedLift
theorem _root_.solution {ℓ φ ψ : MvPowerSeries ι B} (hφ : IsTwistedLift σ g f ℓ φ)
    (hψ : IsTwistedLift σ g f ℓ ψ) : φ = ψ :=
  (existsUnique_twisted σ hf0 hf1 hg0 hg1 hreg hT hdiv
    (constantCoeff_eq_zero_of_two_le_order_sub hφ.2.1 hφ.1)
    (hφ.linear σ hf0 hf1 hg0 hg1)).unique ⟨hφ.2.1, hφ.2.2⟩ ⟨hψ.2.1, hψ.2.2⟩
end IsTwistedLift
end GroundTheory.LocalField.FormalGroup
