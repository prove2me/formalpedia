-- Prove2me | solution 1 for GlobalTheory.DepthRadii.radius_le_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:47.150797+00:00
-- url     : https://prove2.me/submissions/e76d6ffd-5672-4115-91df-5c4f52e8a680

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_DepthRadii_radius_neg_one
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_DepthRadii_radius_anti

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
theorem _root_.solution {p : ℕ} (hp : 3 ≤ p) {k : ℤ} (h : -1 ≤ k) : radius p k ≤ 1 / ((p : ℝ) - 1) := by
  rw [← radius_neg_one hp]
  exact radius_anti hp h
end GlobalTheory.DepthRadii
