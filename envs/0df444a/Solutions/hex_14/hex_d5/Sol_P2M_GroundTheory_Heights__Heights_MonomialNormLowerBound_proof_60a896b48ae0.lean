-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_proof_60a896b48ae0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:58:25.944648+00:00
-- url     : https://prove2.me/submissions/801700b5-b1d0-4bd2-8299-bed6ab455391

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_06.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PMonomialNormLowerBound
import Theorems.hex_30.hex_14.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_prod_mul_pow_9a6d3207231b
import Theorems.hex_ce.hex_af.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_pow_mul_8b3726fcb2ff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Finset
namespace GroundTheory.Heights₂.Heights
namespace MonomialNormLowerBound
theorem _root_.solution : MonomialNormLowerBound.Statement := by
  intro i hi n a ha

  have hnat : (n + i - 1).factorial ≤
      (∏ j, (a j).factorial) * (i - 1).factorial * (i ^ n * (n + i) ^ i) := by
    have h1 := MonomialNormLowerBound.factorial_le_prod_mul_pow i a
    rw [ha] at h1
    calc (n + i - 1).factorial ≤ (n + i) ^ i * n.factorial * (i - 1).factorial :=
          MonomialNormLowerBound.factorial_le_pow_mul i n hi
      _ ≤ (n + i) ^ i * ((∏ j, (a j).factorial) * i ^ n) * (i - 1).factorial := by gcongr
      _ = (∏ j, (a j).factorial) * (i - 1).factorial * (i ^ n * (n + i) ^ i) := by ring
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hA : (0 : ℝ) < (i : ℝ) ^ n * ((n : ℝ) + i) ^ i := by positivity
  have hF : (0 : ℝ) < ((n + i - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hreal : ((n + i - 1).factorial : ℝ) ≤
      (∏ j, ((a j).factorial : ℝ)) * ((i - 1).factorial : ℝ) * ((i : ℝ) ^ n * ((n : ℝ) + i) ^ i) := by
    exact_mod_cast hnat
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hA hF, one_mul]
  exact hreal
end MonomialNormLowerBound
end GroundTheory.Heights₂.Heights
