-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.La_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:37.221848+00:00
-- url     : https://prove2.me/submissions/564e4929-4909-4116-8e0c-6434db112a10

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Theorems.hex_34.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_one_le_level_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (h : Std C0 Cde CE1 CE2 H X) (hC0 : 0 ≤ C0) : C0 ≤ X.La C0 := by
  have h1 := h.loga
  have h2 := h.one_le_level_alt
  unfold Loc.La lambdaScale
  have h3 : (1 : ℝ) ≤ (X.N1 : ℝ) ^ 2 := by nlinarith
  have h4 : C0 * 1 ≤ C0 * (X.N1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h3 hC0
  have h5 : C0 * (X.N1 : ℝ) ^ 2 * 1 ≤ C0 * (X.N1 : ℝ) ^ 2 * Real.log X.a :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith
end Std
end Formalism.MainNotions.ColumnSystems.Pf
