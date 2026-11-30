-- Prove2me | solution 1 for GlobalTheory.T.different_power_unramified_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:32:03.336823+00:00
-- url     : https://prove2.me/submissions/25e280d4-9d89-41a6-9812-691e0f637ff9

import Mathlib
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIff
import Mathlib
import Definitions.hex_88.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SplitUnramifiedPlaces
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIffStatement
import Theorems.hex_64.hex_71.Thm_GlobalTheory_Proof_different_power_unramified_iff_different_pow_and_unramified_iff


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R] (w : GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces.Place p R) (P : Ideal R), P.IsMaximal → (p : R) ∈ P → (P.map w.toOw).IsMaximal → (∀ Q : Ideal R, Q.IsMaximal → Q ≠ P → Q.map w.toOw = ⊤) → (∃ a b : ℕ, 0 < b ∧ (differentIdeal ℤ R).map w.toOw ^ b = Ideal.span {(p : w.Ow) ^ a}) ∧ (w.IsUnramified ↔ (differentIdeal ℤ R).map w.toOw = ⊤) := by
  first | exact @GlobalTheory.Proof.different_power_unramified_iff.different_pow_and_unramified_iff | exact GlobalTheory.Proof.different_power_unramified_iff.different_pow_and_unramified_iff | (intros; apply GlobalTheory.Proof.different_power_unramified_iff.different_pow_and_unramified_iff <;> assumption)
end _root_.GlobalTheory.T
