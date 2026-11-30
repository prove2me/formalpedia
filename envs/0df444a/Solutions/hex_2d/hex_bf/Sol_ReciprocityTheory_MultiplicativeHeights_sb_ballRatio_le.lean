-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.sb_ballRatio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T05:32:00.116906+00:00
-- url     : https://prove2.me/submissions/1d65c0b6-e666-46c4-a959-4bd3f5cead43

import Definitions.hex_2a.hex_dc.Def_ReciprocityTheory_SemistableReduction_ShareSt
import Definitions.hex_49.hex_64.Def_ReciprocityTheory_SemistableReduction_Unipotent
import Definitions.hex_35.hex_0d.Def_ReciprocityTheory_SemistableReduction_ShareBallA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField
open scoped ComplexOrder MatrixOrder
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {r : ℕ} (hr : 0 < r) : ballRatio r ≤ Real.exp (1 / (3 * (r : ℝ))) := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h7 : 1 / (7 * (r : ℝ)) ≤ 1 / 7 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hx : 0 < 1 / (7 * (r : ℝ)) := by positivity
  have he : 1 / (3 * (r : ℝ)) = 7 * (1 / (7 * (r : ℝ))) / 3 := by
    field_simp
    try ring

  have key : ballRatio r ≤ 7 * (1 / (7 * (r : ℝ))) / 3 + 1 := by
    unfold ballRatio
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [he]
  exact key.trans (Real.add_one_le_exp _)
end ReciprocityTheory.MultiplicativeHeights
