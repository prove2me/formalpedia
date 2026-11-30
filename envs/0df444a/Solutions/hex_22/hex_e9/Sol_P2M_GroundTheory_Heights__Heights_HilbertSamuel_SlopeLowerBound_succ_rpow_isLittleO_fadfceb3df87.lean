-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SlopeLowerBound_succ_rpow_isLittleO_fadfceb3df87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:40.236541+00:00
-- url     : https://prove2.me/submissions/2589c5a5-9b85-45d4-95de-e97dc730bee6

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_67.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDegreePositive
import Definitions.hex_4f.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSlopeLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound
theorem _root_.solution (D : ℕ) (hD : 1 ≤ D) :
    (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) - 1)) =o[atTop] fun n : ℕ => (n : ℝ) ^ D := by
  have hcast : (D : ℝ) - 1 = ((D - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hD, Nat.cast_one]
  have h1 : (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) - 1)) = fun n : ℕ => ((n : ℝ) + 1) ^ (D - 1) := by
    funext n; rw [hcast, Real.rpow_natCast]
  rw [h1]
  have hO : (fun n : ℕ => ((n : ℝ) + 1) ^ (D - 1)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (D - 1) := by
    refine IsBigO.of_bound (2 ^ (D - 1)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  exact hO.trans_isLittleO ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show D - 1 < D by omega)).comp_tendsto
    tendsto_natCast_atTop_atTop)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SlopeLowerBound
