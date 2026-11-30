-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_shell_exists_06daf3d048c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:32.336764+00:00
-- url     : https://prove2.me/submissions/db105aab-335b-4a5a-89f0-257d5bc5f541

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution {R s : ℝ} (hR : Real.exp 1 ≤ R) (hs : R ≤ s) :
    ∃ k : ℕ, 2 ^ k * R ≤ s ∧ Real.log s ≤ ((k : ℝ) + 2) * Real.log R := by
  have hRpos : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hR
  have hL : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hR
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := s / R) (y := (2 : ℝ))
    ((one_le_div hRpos).2 hs) one_lt_two
  refine ⟨k, (le_div_iff₀ hRpos).1 hk1, ?_⟩
  have hspos : 0 < s := lt_of_lt_of_le hRpos hs
  have h1 : s < 2 ^ (k + 1) * R := (div_lt_iff₀ hRpos).1 hk2
  have h2 : Real.log s ≤ Real.log (2 ^ (k + 1) * R) := Real.log_le_log hspos h1.le
  rw [Real.log_mul (by positivity) hRpos.ne', Real.log_pow] at h2
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  push_cast at h2
  nlinarith [mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
    mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
