-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Count.one_dim_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T12:56:36.512799+00:00
-- url     : https://prove2.me/submissions/a3998830-cb24-4383-a9c8-d2f48b5cbcf7

import Mathlib
import Definitions.hex_78.hex_64.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiDimensional
import Definitions.hex_78.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumDecayBound
import Theorems.hex_32.hex_58.Thm_GlobalTheory_CompanionTheory_Count_one_dim_partial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Count
namespace GlobalTheory.CompanionTheory.Count
theorem _root_.solution (b : ℝ) (hb : 0 < b) :
    ∑' k : ℕ, ENNReal.ofReal (((1 + ((k : ℝ) + 1) / b) ^ 2)⁻¹) ≤ ENNReal.ofReal b := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := one_dim_partial b hb N
  have h3 : 0 ≤ b ^ 2 / (b + N) := by positivity
  linarith
end GlobalTheory.CompanionTheory.Count
