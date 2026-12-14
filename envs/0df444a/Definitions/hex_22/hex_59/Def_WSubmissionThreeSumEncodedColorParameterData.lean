-- Prove2me | Definitions.hex_22.hex_59.Def_WSubmissionThreeSumEncodedColorParameterData
-- name    : WSubmissionThreeSumEncodedColorParameterData
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:06:28.722202+00:00
-- url     : https://prove2.me/theorems/22591cef-a3ac-5592-87d8-ba75ad168232
-- title:
--   W module Submission.ThreeSum.EncodedColorParameterData
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c6.hex_4c.Def_WSubmissionThreeSumLightParameterInit
import Definitions.hex_8d.hex_aa.Def_WSubmissionThreeSumColorParameters
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Physical control reads for one selected-color workspace -/

namespace ThreeSum.EncodedColorParameterData

open Light Scales BandScales

theorem reads {μ : ℕ → ℤ} {params n : ℕ} (H : Seg μ params (LightParameterInit.values n)) :
    μ params=(inputBits n : ℤ) ∧ μ (params+1)=(microHalf (inputBits n) : ℤ) ∧
    μ (params+3)=(blockCount (inputBits n) : ℤ) ∧ μ (params+4)=(mu n : ℤ) ∧
    μ (params+14)=(radix n : ℤ) ∧ μ (params+17)=(bandSize n : ℤ) ∧
    μ (params+18)=(primeWindow n : ℤ) := by
  have h (i : ℕ) (hi : i < 19) := H.getD (i := i)
    (by simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,
      LightLocalCounts.values,LightGlobalSizes.values] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [LightParameterInit.values,LightScales.values] using h 0 (by omega)
  · simpa [LightParameterInit.values,LightScales.values] using h 1 (by omega)
  · simpa [LightParameterInit.values,LightScales.values] using h 3 (by omega)
  · simpa [LightParameterInit.values,LightScales.values] using h 4 (by omega)
  · simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values_scales] using h 14 (by omega)
  · simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values_scales] using h 17 (by omega)
  · simpa [LightParameterInit.values,LightScales.values,LightLocalParameters.values,LightLocalCounts.values,
      LightGlobalSizes.values_scales] using h 18 (by omega)

theorem color_reads {μ : ℕ → ℤ} {row W : ℕ} {color : Coloring.Parameter W}
    (H : Seg μ row (ColorParameters.fields color)) :
    μ row=(color.1.1.val : ℤ) ∧ μ (row+1)=(color.1.2.val : ℤ) ∧
    μ (row+2)=((color.2 (false,false)).val : ℤ) ∧ μ (row+3)=((color.2 (false,true)).val : ℤ) ∧
    μ (row+4)=((color.2 (true,false)).val : ℤ) ∧ μ (row+5)=((color.2 (true,true)).val : ℤ) := by
  have h (i : ℕ) (hi : i < 6) := H.getD (i := i) (by simpa [ColorParameters.fields] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [ColorParameters.fields] using h 0 (by omega)
  · simpa [ColorParameters.fields] using h 1 (by omega)
  · simpa [ColorParameters.fields] using h 2 (by omega)
  · simpa [ColorParameters.fields] using h 3 (by omega)
  · simpa [ColorParameters.fields] using h 4 (by omega)
  · simpa [ColorParameters.fields] using h 5 (by omega)

end ThreeSum.EncodedColorParameterData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


