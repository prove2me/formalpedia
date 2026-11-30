-- Prove2me | solution 1 for GlobalTheory.T.exists_localization_away_from_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:29:05.620938+00:00
-- url     : https://prove2.me/submissions/1b92dcb4-5de9-4ec6-a85e-1d72c0b074ca

import Mathlib
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrime
import Mathlib
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Theorems.hex_b4.hex_31.Thm_GlobalTheory_exists_subring_pid_localization_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ), p.Prime → ∃ R : Subring F, IsPrincipalIdealRing R ∧
    ∀ x : F, x ∈ R ↔ ∃ s : ℕ, s.Coprime p ∧ IsIntegral ℤ ((s : F) * x) := by
  first | exact @GlobalTheory.exists_subring_pid_localization_coprime | exact GlobalTheory.exists_subring_pid_localization_coprime | (intros; apply GlobalTheory.exists_subring_pid_localization_coprime <;> assumption)
end _root_.GlobalTheory.T
