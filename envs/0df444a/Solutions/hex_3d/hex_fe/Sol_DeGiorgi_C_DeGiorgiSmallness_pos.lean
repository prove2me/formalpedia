-- Prove2me | solution 1 for DeGiorgi.C_DeGiorgiSmallness_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:34:33.43777+00:00
-- url     : https://prove2.me/submissions/56ecb615-6a65-42f8-90ea-515adb4a64df

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {K : ℝ} (hK : 0 < K) :
    0 < C_DeGiorgiSmallness d K := by
  rw [C_DeGiorgiSmallness]
  have hA_pos : 0 < K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have hB_pos : 0 < deGiorgiRecurrenceBase d := by
    rw [deGiorgiRecurrenceBase]
    positivity
  exact mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
end DeGiorgi
