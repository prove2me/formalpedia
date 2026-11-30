-- Prove2me | solution 1 for GlobalTheory.T.pow_dvd_bound_or_exists_valuationSubring_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T23:43:15.017255+00:00
-- url     : https://prove2.me/submissions/9352d642-45f0-4276-9485-79cf8cd6cce2

import Mathlib
import Definitions.hex_d8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedPowersOrExistsValuationSubringDvd
import Definitions.hex_c6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedPowersOrExistsValuationSubringDvdStatement
import Theorems.hex_e6.hex_02.Thm_GlobalTheory_bounded_powers_or_exists_valuationSubring_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (u x : R) (M : ℕ), u ∈ nonZeroDivisors R → (∀ r, IsUnit (1 - u * r)) → (∃ c : ℕ, ∀ n : ℕ, u ^ (M * n) ∣ u ^ c * x ^ n) ∨ ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (V : ValuationSubring L) (f : R →+* ↥V), f u ≠ 0 ∧ ¬ IsUnit (f u) ∧ f x ∣ f u ^ M := by
  first | exact @GlobalTheory.bounded_powers_or_exists_valuationSubring_dvd | exact GlobalTheory.bounded_powers_or_exists_valuationSubring_dvd | (intros; apply GlobalTheory.bounded_powers_or_exists_valuationSubring_dvd <;> assumption)
end _root_.GlobalTheory.T
