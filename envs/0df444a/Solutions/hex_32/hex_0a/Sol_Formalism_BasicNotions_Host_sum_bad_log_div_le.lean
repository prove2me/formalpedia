-- Prove2me | solution 1 for Formalism.BasicNotions.Host.sum_bad_log_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:35:52.938038+00:00
-- url     : https://prove2.me/submissions/786285d4-dfea-4dfd-85a1-9947dc8e0f90

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Theorems.hex_08.hex_53.Thm_Formalism_BasicNotions_Host_card_bad_sdiff_le
import Theorems.hex_9f.hex_b8.Thm_Formalism_BasicNotions_Host_sum_small_log_le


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
theorem _root_.solution (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ Nat.primeFactors (2 * (discr H.E).natAbs) ∪ S, Real.log p / ((p : ℝ) - 1) ≤
      S.card + 2 + 4 * Real.log H.rdE := by
  set U := Nat.primeFactors (2 * (discr H.E).natAbs) ∪ S with hU
  have hprime : ∀ p ∈ U, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact hS p h
  have hterm1 : ∀ p ∈ U, Real.log p / ((p:ℝ) - 1) ≤ 1 := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    rw [div_le_one (by linarith)]
    exact Real.log_le_sub_one_of_pos (by linarith)
  have hterm2 : ∀ p ∈ U, Real.log p / ((p:ℝ) - 1) ≤ Real.log p := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    exact div_le_self (Real.log_natCast_nonneg p) (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not U (· ∈ H.small)]
  have hA : ∑ p ∈ U.filter (· ∈ H.small), Real.log p / ((p:ℝ) - 1) ≤ 4 * Real.log H.rdE := by
    calc _ ≤ ∑ p ∈ U.filter (· ∈ H.small), Real.log (p:ℝ) :=
          Finset.sum_le_sum fun p hp => hterm2 p (Finset.mem_filter.mp hp).1
      _ ≤ ∑ p ∈ H.small, Real.log (p:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
            (fun p _ _ => Real.log_natCast_nonneg p)
      _ ≤ _ := sum_small_log_le H
  have hB : ∑ p ∈ U.filter (· ∉ H.small), Real.log p / ((p:ℝ) - 1) ≤ S.card + 2 := by
    calc _ ≤ ∑ p ∈ U.filter (· ∉ H.small), (1:ℝ) :=
          Finset.sum_le_sum fun p hp => hterm1 p (Finset.mem_filter.mp hp).1
      _ = ((U \ H.small).card : ℝ) := by rw [Finset.sum_const, nsmul_one, Finset.sdiff_eq_filter]
      _ ≤ _ := by exact_mod_cast card_bad_sdiff_le H S
  linarith
end Formalism.BasicNotions.Host
