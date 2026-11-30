-- Prove2me | solution 1 for GlobalTheory.T.nilpotent_approximation_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:46:25.838066+00:00
-- url     : https://prove2.me/submissions/75345edf-c978-44e8-99e1-1c2478614b27

import Mathlib
import Definitions.hex_dd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHermitianDiagonalizationUnits
import Mathlib
import Definitions.hex_af.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentApproximationSurjective
import Theorems.hex_64.hex_83.Thm_GlobalTheory_surj_mod_of_surj_mod_map_sup_of_pow_map_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra B A] (I : Ideal B) (K : Ideal A) (N : ℕ), (∀ a : A, ∃ b : B, a - algebraMap B A b ∈ I.map (algebraMap B A) ⊔ K) → (I ^ N).map (algebraMap B A) ≤ K → ∀ a : A, ∃ b : B, a - algebraMap B A b ∈ K := by
  first | (exact @GlobalTheory.surj_mod_of_surj_mod_map_sup_of_pow_map_le) | (exact GlobalTheory.surj_mod_of_surj_mod_map_sup_of_pow_map_le) | (intros; apply GlobalTheory.surj_mod_of_surj_mod_map_sup_of_pow_map_le <;> assumption)
end _root_.GlobalTheory.T
