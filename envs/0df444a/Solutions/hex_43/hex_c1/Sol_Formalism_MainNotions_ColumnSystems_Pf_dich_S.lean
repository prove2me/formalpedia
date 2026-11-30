-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dich_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:04:46.088629+00:00
-- url     : https://prove2.me/submissions/764dbcb4-f5ec-4e6c-a17b-17c8a2ddbccd

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_83.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_poly_S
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
theorem _root_.solution {a b' de ε be E0 Q Qj P pd g A A0 : ℝ} (ha : 0 < a) (hb : 0 < b') (hP : 0 < P) (hpd : 0 < pd)
    (hQj : P * pd = Qj) (hQ : Qj ≤ Q) (hε : 0 ≤ ε) (hde : 40 * ε ≤ de) (hde6 : de < 1 / 6)
    (hbe : be ≤ de / 2 - 18 * ε) (hbe0 : 0 ≤ be) (hN5 : E0 / a + Q / a ≤ ε) (hg : g ≤ b' * (1 + be))
    (hA : A * P ≤ g) (hA0 : (a - E0) / Qj - 1 < A0) (hS : pd < a / b' * (1 - 2 * de)) :
    A * (1 + de) < A0 := by
  have hde0 : 0 ≤ de := by linarith
  have hQj0 : 0 < Qj := by rw [← hQj]; positivity
  have h1 : pd * b' < a * (1 - 2 * de) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hb] at hS; exact hS
  have h2 : A * Qj ≤ b' * (1 + be) * pd := by
    rw [← hQj, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans hA hg) hpd.le
  have h3 : b' * (1 + be) * pd ≤ a * (1 - 2 * de) * (1 + be) := by
    have := mul_le_mul_of_nonneg_right h1.le (by linarith : (0 : ℝ) ≤ 1 + be)
    linarith
  have h4 := poly_S hε hde hde6 hbe
  have h5 : a * (1 - ε) < A0 * Qj := by
    have e1 : E0 + Q ≤ ε * a := by
      rw [← add_div, div_le_iff₀ ha] at hN5; exact hN5
    have e2 : (a - E0) / Qj - 1 = (a - E0 - Qj) / Qj := by field_simp
    rw [e2, div_lt_iff₀ hQj0] at hA0
    linarith
  have h6 : A * (1 + de) * Qj ≤ a * (1 - ε) := by
    have e1 : A * Qj * (1 + de) ≤ a * (1 - 2 * de) * (1 + be) * (1 + de) :=
      mul_le_mul_of_nonneg_right (le_trans h2 h3) (by linarith)
    have e2 : a * ((1 - 2 * de) * (1 + be) * (1 + de)) ≤ a * (1 - ε) := mul_le_mul_of_nonneg_left h4 ha.le
    linarith
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h6 h5) hQj0.le
end Formalism.MainNotions.ColumnSystems.Pf
