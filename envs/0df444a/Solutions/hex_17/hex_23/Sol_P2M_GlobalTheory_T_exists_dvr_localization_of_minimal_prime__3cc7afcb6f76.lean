-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_dvr_localization_of_minimal_prime__3cc7afcb6f76
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:12:32.282349+00:00
-- url     : https://prove2.me/submissions/b93ca742-ac32-4b21-b6b0-5983fd38a9fd

import Mathlib
import Definitions.hex_00.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLocalizationOfMinimalPrime
import Mathlib
import Definitions.hex_e4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLocalizationOfMinimalPrimeStatement
import Theorems.hex_3a.hex_db.Thm_GlobalTheory_exists_dvr_localization_of_minimal_prime
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {κ : Type} [Field κ] (R : Subring κ) [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R κ] (Q : Ideal R) [Q.IsPrime], Q ≠ ⊥ → (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≤ Q → p = Q) → ∃ W : ValuationSubring κ, IsDiscreteValuationRing W ∧ (∀ r : R, (r : κ) ∈ W) ∧ (∀ r : R, r ∉ Q → (r : κ)⁻¹ ∈ W) ∧ (∀ r : R, r ∈ Q → r ≠ 0 → (r : κ)⁻¹ ∉ W) ∧ (∀ w ∈ W, ∃ b s : R, s ∉ Q ∧ w = b / s) := by
  first | exact @GlobalTheory.exists_dvr_localization_of_minimal_prime | exact GlobalTheory.exists_dvr_localization_of_minimal_prime | (intros; apply GlobalTheory.exists_dvr_localization_of_minimal_prime <;> assumption)
end _root_.GlobalTheory.T
