-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ratio_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:55.03916+00:00
-- url     : https://prove2.me/submissions/3bffdfa0-f39f-48e4-85d3-a8143fe426d5

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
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
theorem _root_.solution {a x t δ Qj A0 E0 Q D : ℝ} (ha : 0 < a) (hδ : δ = D + E0 + Q) (hδ0 : 0 ≤ δ / a) (hx1 : a ≤ x)
    (hx2 : x ≤ a + D) (ht : 1 ≤ t) (hQj1 : 1 ≤ Qj) (hQ1 : 1 ≤ Q) (hfl : a - E0 < Qj * (A0 + 1)) :
    (1 + -(δ / a)) * (x + t) ≤ Qj * (A0 + t) := by
  have ha' : a ≠ 0 := ha.ne'
  have hua : δ / a * a = δ := by field_simp
  have hD : 0 ≤ D := by linarith
  have hR : a - E0 + (t - 1) < Qj * (A0 + t) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hQj1) (sub_nonneg.2 ht)]
  have hL : (1 + -(δ / a)) * (x + t) ≤ a - E0 - Q + t := by
    rcases le_or_gt 0 (1 + -(δ / a)) with hc | hc
    · have h1 : (1 + -(δ / a)) * (x + t) ≤ (1 + -(δ / a)) * (a + D + t) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      have h2 : 0 ≤ δ / a * (D + t) := mul_nonneg hδ0 (by linarith)
      nlinarith
    · have h1 : (1 + -(δ / a)) * (x + t) ≤ (1 + -(δ / a)) * (a + t) :=
        mul_le_mul_of_nonpos_left (by linarith) hc.le
      have h2 : 0 ≤ δ / a * t := mul_nonneg hδ0 (by linarith)
      nlinarith
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
