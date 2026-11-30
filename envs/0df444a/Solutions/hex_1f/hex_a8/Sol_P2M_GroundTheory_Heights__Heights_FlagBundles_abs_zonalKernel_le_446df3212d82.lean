-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_abs_zonalKernel_le_446df3212d82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:32:24.99721+00:00
-- url     : https://prove2.me/submissions/aceb6943-4e03-42b2-8627-b251f6d5665b

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Ioo (-1 : ℝ) 1) (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) :
    |zonalKernel c₁ c₂| ≤ -(1 / 2) * Real.log ((1 - c₁ ^ 2) / 4) := by
  obtain ⟨a₁, b₁⟩ := h₁
  obtain ⟨a₂, b₂⟩ := h₂
  have hmax₁ : c₁ ≤ max c₁ c₂ := le_max_left _ _
  have hmax₂ : max c₁ c₂ ≤ 1 := max_le b₁.le b₂
  have hmin₁ : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hmin₂ : -1 ≤ min c₁ c₂ := le_min a₁.le a₂
  have hpos : 0 < (1 - c₁ ^ 2) / 4 := by nlinarith
  have hle : (1 - c₁ ^ 2) / 4 ≤ (1 + max c₁ c₂) * (1 - min c₁ c₂) / 4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + max c₁ c₂) (by linarith : 0 ≤ c₁ - min c₁ c₂),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c₁) (by linarith : 0 ≤ max c₁ c₂ - c₁)]
  have hle₁ : (1 + max c₁ c₂) * (1 - min c₁ c₂) / 4 ≤ 1 := by
    nlinarith [mul_le_mul (by linarith : 1 + max c₁ c₂ ≤ 2) (by linarith : 1 - min c₁ c₂ ≤ 2)
      (by linarith) (by norm_num : (0 : ℝ) ≤ 2)]
  have l₁ := Real.log_le_log hpos hle
  have l₂ := Real.log_nonpos (hpos.le.trans hle) hle₁
  rw [zonalKernel, abs_of_nonpos (by linarith)]
  linarith
end GroundTheory.Heights₂.Heights.FlagBundles
