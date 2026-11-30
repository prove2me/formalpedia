-- Prove2me | solution 1 for Formalism.BasicNotions.Host.card_bad_sdiff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:54:05.108321+00:00
-- url     : https://prove2.me/submissions/2afc6a1d-9aa8-446b-b1d5-47f3960b4506

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Theorems.hex_26.hex_66.Thm_Formalism_BasicNotions_Host_bad_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Host
theorem _root_.solution (S : Finset ℕ) :
    ((Nat.primeFactors (2 * (discr H.E).natAbs) ∪ S) \ H.small).card ≤ S.card + 2 := by
  calc _ ≤ (S ∪ {H.q, H.d}).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_sdiff, Finset.mem_union] at hp
        rcases hp.1 with h | h
        · have hb := bad_subset H h
          rw [Finset.mem_union] at hb
          rcases hb with h' | h'
          · exact absurd h' hp.2
          · exact Finset.mem_union_right _ h'
        · exact Finset.mem_union_left _ h
    _ ≤ S.card + ({H.q, H.d} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ S.card + 2 := by
        have h2 : ({H.q, H.d} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
end Formalism.BasicNotions.Host
