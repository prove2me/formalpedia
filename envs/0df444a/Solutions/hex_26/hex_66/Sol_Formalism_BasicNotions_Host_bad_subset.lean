-- Prove2me | solution 1 for Formalism.BasicNotions.Host.bad_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:41:25.062971+00:00
-- url     : https://prove2.me/submissions/e4cc04f5-ef07-40e7-b749-8bfddabd6bfb

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c9.hex_98.Thm_Formalism_HC_HostRaw_dvd_condN_iff_small
import Theorems.hex_17.hex_8e.Thm_Formalism_HC_HostRaw_two_dvd_condN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Host
theorem _root_.solution : Nat.primeFactors (2 * (discr H.E).natAbs) ⊆ H.small ∪ {H.q, H.d} := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpd, -⟩ := hp
  have hc : p ∣ H.condN := by
    rcases (Nat.Prime.dvd_mul hpp).1 hpd with h2 | h2
    · rw [(Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h2]
      exact H.two_dvd_condN
    · exact H.der.discr_primes.1 p hpp (Int.natCast_dvd.2 h2)
  rcases (H.dvd_condN_iff_small hpp).1 hc with h | h | h
  · exact Finset.mem_union_left _ h
  · simp [h]
  · simp [h]
end Formalism.BasicNotions.Host
