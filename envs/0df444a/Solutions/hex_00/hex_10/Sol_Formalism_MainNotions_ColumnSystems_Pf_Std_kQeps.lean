-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.kQeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:44.255092+00:00
-- url     : https://prove2.me/submissions/cff6a4f5-a3a6-4423-8bc0-edda9d7fb7d7

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_a0.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps_ge
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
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
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) : X.k * X.Q ≤ eps X C0 * X.b' := by
  have hk5 := h.k5
  have hk : 0 < X.k := by linarith
  have hQ0 : 0 < X.Q := by linarith [h.Q1]
  have h1 := h.kQ hH
  have h2 : 1 / X.k * X.b' ≤ eps X C0 * X.b' := mul_le_mul_of_nonneg_right h.eps_ge h.bpos.le
  have h3 : X.k * X.Q ≤ 1 / X.k * X.b' := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk]
    have : X.k * X.Q * X.k ≤ X.k ^ 3 * X.Q := by
      have : X.k * X.Q * X.k * 1 ≤ X.k * X.Q * X.k * X.k :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  linarith
end Std
end Formalism.MainNotions.ColumnSystems.Pf
