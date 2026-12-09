-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.column_second_goal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:42.791965+00:00
-- url     : https://prove2.me/submissions/16c23ac8-9427-42ae-93bc-ef94f3ff5ccb

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {W S mu NE eps de A0 Ai B T N1 p : ℝ} (hW : W ≤ Ai + N1 * T) (hT : T * p = 3 * Ai)
    (hp0 : 0 < p) (hN1p : 3 * N1 ≤ eps * p) (hAi0 : 0 ≤ Ai)
    (hS : S ≤ 2 * (eps * A0) + NE) (hmu : mu + NE ≤ B) (hB : B ≤ 4 * (eps * A0)) (heps0 : 0 ≤ eps)
    (h40 : 40 * eps ≤ de) (hde6 : de < 1 / 6) (hA0 : 0 ≤ A0) (hdich : Ai * (1 + de) < A0) : W + S + mu ≤ A0 := by
  have hde0 : 0 ≤ de := by linarith
  have h1 : N1 * T ≤ eps * Ai := by
    have a1 : N1 * T * p ≤ eps * Ai * p := by
      have e : N1 * T * p = 3 * N1 * Ai := by
        calc N1 * T * p = N1 * (T * p) := by ring
          _ = 3 * N1 * Ai := by rw [hT]; ring
      have a2 : 3 * N1 * Ai ≤ eps * p * Ai := mul_le_mul_of_nonneg_right hN1p hAi0
      rw [e]
      linarith
    exact le_of_mul_le_mul_right a1 hp0
  have h2 : Ai * (1 + de) * (1 + eps) ≤ A0 * (1 + eps) := mul_le_mul_of_nonneg_right hdich.le (by linarith)
  have h3 : 0 ≤ eps * A0 := mul_nonneg heps0 hA0
  have h4 : eps * A0 * de ≤ eps * A0 * (1 / 6) := mul_le_mul_of_nonneg_left hde6.le h3
  have h5 : 40 * eps * A0 ≤ de * A0 := mul_le_mul_of_nonneg_right h40 hA0
  have h6 : (Ai * (1 + eps) + 6 * (eps * A0)) * (1 + de) ≤ A0 * (1 + de) := by
    have e : (Ai * (1 + eps) + 6 * (eps * A0)) * (1 + de) =
        Ai * (1 + de) * (1 + eps) + 6 * (eps * A0) + 6 * (eps * A0 * de) := by ring
    rw [e]
    linarith
  have h7 : Ai * (1 + eps) + 6 * (eps * A0) ≤ A0 := le_of_mul_le_mul_right h6 (by linarith)
  linarith
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
