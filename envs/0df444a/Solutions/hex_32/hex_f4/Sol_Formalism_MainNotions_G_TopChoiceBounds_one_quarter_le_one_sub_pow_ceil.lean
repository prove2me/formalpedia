-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.one_quarter_le_one_sub_pow_ceil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:11.324031+00:00
-- url     : https://prove2.me/submissions/29a52940-975c-425f-b8d0-5c3f2c956a0d

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_71.hex_d1.Thm_Formalism_MainNotions_G_TopChoiceBounds_exp_four_thirds_le_four
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10) : (1 : ℝ) / 4 ≤ (1 - δ) ^ ⌈1 / δ⌉₊ := by
  have h1δ : 0 < 1 - δ := by linarith
  have hu : (⌈1 / δ⌉₊ : ℝ) ≤ 1 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hy : 1 / (1 - δ) ≤ Real.exp (δ / (1 - δ)) := by
    have h := Real.add_one_le_exp (δ / (1 - δ))
    have e : δ / (1 - δ) + 1 = 1 / (1 - δ) := by field_simp; ring
    linarith
  have hpow : (1 / (1 - δ)) ^ ⌈1 / δ⌉₊ ≤ 4 := by
    calc (1 / (1 - δ)) ^ ⌈1 / δ⌉₊ ≤ Real.exp (δ / (1 - δ)) ^ ⌈1 / δ⌉₊ :=
          pow_le_pow_left₀ (by positivity) hy _
      _ = Real.exp ((⌈1 / δ⌉₊ : ℝ) * (δ / (1 - δ))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (4 / 3) := by
          apply Real.exp_le_exp.2
          calc (⌈1 / δ⌉₊ : ℝ) * (δ / (1 - δ)) ≤ (1 / δ + 1) * (δ / (1 - δ)) :=
                mul_le_mul_of_nonneg_right hu (by positivity)
            _ = (1 + δ) / (1 - δ) := by field_simp
            _ ≤ 4 / 3 := by
                rw [div_le_iff₀ h1δ]
                linarith
      _ ≤ 4 := exp_four_thirds_le_four
  have e : (1 / (1 - δ)) ^ ⌈1 / δ⌉₊ = 1 / (1 - δ) ^ ⌈1 / δ⌉₊ := by rw [div_pow, one_pow]
  rw [e] at hpow
  have hq : 0 < (1 - δ) ^ ⌈1 / δ⌉₊ := by positivity
  rw [div_le_iff₀ hq] at hpow
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
