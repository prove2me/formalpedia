-- Prove2me | solution 1 for GlobalTheory.T.divisibility_of_vanishing_powers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:13.135679+00:00
-- url     : https://prove2.me/submissions/c812a1ea-33f9-4e6a-8f2c-b2b49ce9a78b

import Mathlib
import Definitions.hex_ff.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityOfVanishingPowers
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_12.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityOfVanishingPowersStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R C ι : Type) [CommRing R] [Field C] (f : ι → (R →+* C)) (ξ : R), ξ ∈ nonZeroDivisors R → (∀ i, f i ξ = 0) → (∀ r : R, (∀ i, f i r = 0) → ξ ∣ r) → ∀ (n : ℕ) (r : R), (∀ i, ∃ s : R, f i s ≠ 0 ∧ ξ ^ n ∣ s * r) → ξ ^ n ∣ r := by
  first | exact @GlobalTheory.DetInv.dvd_pow_of_local_dvd_pow | exact GlobalTheory.DetInv.dvd_pow_of_local_dvd_pow | (intros; apply GlobalTheory.DetInv.dvd_pow_of_local_dvd_pow <;> assumption)
end _root_.GlobalTheory.T
