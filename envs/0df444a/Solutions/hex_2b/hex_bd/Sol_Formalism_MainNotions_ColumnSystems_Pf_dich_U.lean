-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dich_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:04:50.414141+00:00
-- url     : https://prove2.me/submissions/73f217fd-5c9d-4060-99f8-fdfc751ad64a

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_c3.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_poly_U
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {a b' de ε be E0 Qj P pd g A A0 k : ℝ} (hb : 0 < b') (hP : 0 < P) (hpd : 0 < pd)
    (hQj : P * pd = Qj) (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6)
    (hbe : be ≤ de / 2 - 18 * ε) (hE0 : 0 ≤ E0) (hg : b' * (1 - be) ≤ g) (hkP : k * P ≤ ε * b')
    (hA : g - k * P < A * P) (hA0 : A0 ≤ (a - E0) / Qj) (hU : a / b' * (1 + 2 * de) < pd) :
    A0 < A * (1 - de) := by
  have hde0 : 0 ≤ de := by linarith
  have hQj0 : 0 < Qj := by rw [← hQj]; positivity
  have h1 : a * (1 + 2 * de) < pd * b' := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb] at hU; exact hU
  have h2 : A0 * Qj ≤ a := by
    rw [le_div_iff₀ hQj0] at hA0; linarith
  have h3 : b' * (1 - be - ε) < A * P := by nlinarith
  have h4 : b' * (1 - be - ε) * pd < A * Qj := by
    rw [← hQj, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h3 hpd
  have h5 := poly_U hε hde hde6 hbe
  have hv : 0 < (1 - de) * (1 + 2 * de) := mul_pos (by linarith) (by linarith)
  have h6 : pd * b' ≤ b' * (1 - be - ε) * pd * ((1 - de) * (1 + 2 * de)) := by
    have := mul_le_mul_of_nonneg_left h5 (mul_pos hpd hb).le
    linarith
  have h7 : b' * (1 - be - ε) * pd * ((1 - de) * (1 + 2 * de)) < A * Qj * ((1 - de) * (1 + 2 * de)) :=
    mul_lt_mul_of_pos_right h4 hv
  have h8 : A0 * Qj * (1 + 2 * de) ≤ a * (1 + 2 * de) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h9 : A0 * (Qj * (1 + 2 * de)) < A * (1 - de) * (Qj * (1 + 2 * de)) := by linarith
  exact lt_of_mul_lt_mul_right h9 (mul_pos hQj0 (by linarith)).le
end Formalism.MainNotions.ColumnSystems.Pf
