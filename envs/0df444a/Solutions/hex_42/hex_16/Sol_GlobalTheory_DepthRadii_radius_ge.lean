-- Prove2me | solution 1 for GlobalTheory.DepthRadii.radius_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:59:04.997989+00:00
-- url     : https://prove2.me/submissions/b351be2f-0ffa-469f-90f7-94ec723d2229

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
theorem _root_.solution {p : ℕ} (hp : 3 ≤ p) (k : ℤ) : 1 / ((p : ℝ) ^ 2 - 1) ≤ radius p k := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold radius
  have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have : 0 < (p : ℝ) ^ (-(2 * k + 1)) := zpow_pos (by linarith) _
  exact div_le_div_of_nonneg_right (by linarith) hden.le
end GlobalTheory.DepthRadii
