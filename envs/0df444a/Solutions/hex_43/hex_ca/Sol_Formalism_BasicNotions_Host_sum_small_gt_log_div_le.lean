-- Prove2me | solution 1 for Formalism.BasicNotions.Host.sum_small_gt_log_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:18.140385+00:00
-- url     : https://prove2.me/submissions/3e697ce6-13a6-40fa-9eb0-b7a26634152c

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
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
theorem _root_.solution {B : ℕ} (hB : 1 ≤ B) (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ H.small ∧ B < p) :
    ∑ p ∈ T, Real.log p / ((p : ℝ) - 1) ≤ 4 * Real.log H.rdE / B := by
  have hB0 : (0:ℝ) < B := by exact_mod_cast hB
  calc ∑ p ∈ T, Real.log p / ((p : ℝ) - 1) ≤ ∑ p ∈ T, Real.log p / (B:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hBp : B < p := (hT p hp).2
        have hBp' : (B:ℝ) ≤ (p:ℝ) - 1 := by
          have : ((B + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hBp
          push_cast at this
          linarith
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hB0 hBp'
    _ = (∑ p ∈ T, Real.log (p:ℝ)) / B := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ p ∈ H.small, Real.log (p:ℝ)) / B := by
        apply div_le_div_of_nonneg_right _ hB0.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (hT p hp).1)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ ≤ 4 * Real.log H.rdE / B := div_le_div_of_nonneg_right (sum_small_log_le H) hB0.le
end Formalism.BasicNotions.Host
