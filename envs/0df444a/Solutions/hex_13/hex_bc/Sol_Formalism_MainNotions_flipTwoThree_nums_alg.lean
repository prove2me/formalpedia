-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nums_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:23:10.758303+00:00
-- url     : https://prove2.me/submissions/ff7cbad8-1848-4560-af9c-a5a47fb7ee5d

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (N m l b' cL Cc Cn T G : ℝ) (hN : 1 ≤ N) (hm : 1 ≤ m) (hl1 : 1 ≤ l) (hlm : l ≤ m)
    (hK : cL + Cc + 6 * Cn + 9 ≤ m) (hcL : 3 ≤ cL) (hCc : 0 ≤ Cc) (hCn : 1 ≤ Cn) (hT : T ≤ Cc * m * l)
    (hG : G ≤ 2 * Cn * l) (hb : N * m ^ 4 ≤ b') :
    N ^ 2 * (cL * l + T) ≤ N * b' ∧ N * (cL * l) + T ≤ b' ∧
    m ^ 2 * N ^ 2 * (cL * l + T + G) ≤ N * b' * (cL * l) ∧ (1 + 2 * (2 * Cn + 4)) * m ^ 3 * N ≤ b' := by
  have hm0 : 0 ≤ m := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hcL0 : 0 ≤ cL := by linarith
  have hCcm : Cc ≤ m := by linarith
  have hcLm : cL + Cc ≤ m := by linarith
  have hml : 0 ≤ m * l := mul_nonneg hm0 hl0
  have hmm : 0 ≤ m * m := mul_nonneg hm0 hm0
  have hA1 : cL * l ≤ cL * m * l := by
    nlinarith [mul_nonneg (mul_nonneg hcL0 hl0) (sub_nonneg.mpr hm)]
  have hA2 : (cL + Cc) * (m * l) ≤ m * (m * l) := mul_le_mul_of_nonneg_right hcLm hml
  have hA3 : m * m * l ≤ m * m * m := mul_le_mul_of_nonneg_left hlm hmm
  have hA : cL * l + Cc * m * l ≤ m ^ 3 := by nlinarith
  have hm34 : m ^ 3 ≤ m ^ 4 := by nlinarith [mul_nonneg (pow_nonneg hm0 3) (sub_nonneg.mpr hm)]
  have hNm3 : N * m ^ 3 ≤ b' := by nlinarith [mul_le_mul_of_nonneg_left hm34 hN0]
  have hX : N * (cL * l + T) ≤ b' := by
    nlinarith [mul_le_mul_of_nonneg_left (show cL * l + T ≤ m ^ 3 by linarith) hN0]
  have ga : N ^ 2 * (cL * l + T) ≤ N * b' := by
    nlinarith [mul_le_mul_of_nonneg_left hX hN0]
  have hCml : 0 ≤ Cc * m * l := mul_nonneg (mul_nonneg hCc hm0) hl0
  have gb : N * (cL * l) + T ≤ b' := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) hCml, mul_le_mul_of_nonneg_left hA hN0]
  have hB2 : Cc * m ≤ m * m := mul_le_mul_of_nonneg_right hCcm hm0
  have hB : cL + Cc * m + 2 * Cn ≤ m ^ 2 * cL := by
    nlinarith [hB2, mul_nonneg hm0 (sub_nonneg.mpr hm), mul_nonneg (sub_nonneg.mpr hcL) hmm]
  have hY : cL * l + T + G ≤ m ^ 2 * (cL * l) := by
    nlinarith [mul_le_mul_of_nonneg_left hB hl0]
  have hmN : 0 ≤ m ^ 2 * N ^ 2 := by positivity
  have hNcl : 0 ≤ N * (cL * l) := mul_nonneg hN0 (mul_nonneg hcL0 hl0)
  have gc : m ^ 2 * N ^ 2 * (cL * l + T + G) ≤ N * b' * (cL * l) := by
    nlinarith [mul_le_mul_of_nonneg_left hY hmN, mul_le_mul_of_nonneg_right hb hNcl]
  have gd : (1 + 2 * (2 * Cn + 4)) * m ^ 3 * N ≤ b' := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m - (1 + 2 * (2 * Cn + 4)) by linarith)
      (mul_nonneg (pow_nonneg hm0 3) hN0)]
  exact ⟨ga, gb, gc, gd⟩
end Formalism.MainNotions.flipTwoThree
