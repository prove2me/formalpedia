-- Prove2me | solution 1 for Formalism.MainNotions.S.linear_le_pow_eight_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:15:36.364605+00:00
-- url     : https://prove2.me/submissions/c2ea398d-7d51-4827-b6bb-eb6730423b94

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.S
theorem _root_.solution (a B : ℝ) (ha : 0 < a) : ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ y : ℝ, Y0 ≤ y → B * y ≤ a * y ^ 8 := by
  refine ⟨max 1 (B / a), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : B / a ≤ y := le_trans (le_max_right _ _) hy
  have hy2' : B ≤ a * y := by
    rw [div_le_iff₀ ha] at hy2; linarith
  have hp : y ^ 2 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
  have h2 : B * y ≤ a * y ^ 2 := by nlinarith
  have h3 : a * y ^ 2 ≤ a * y ^ 8 := mul_le_mul_of_nonneg_left hp ha.le
  linarith
end Formalism.MainNotions.S
