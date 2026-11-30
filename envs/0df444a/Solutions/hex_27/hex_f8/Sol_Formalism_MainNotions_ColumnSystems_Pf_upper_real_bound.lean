-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.upper_real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:59.542431+00:00
-- url     : https://prove2.me/submissions/9959e481-3fb1-4533-869a-f40832ac77f8

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_91.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_poly_upper_bound_delta
import Theorems.hex_73.hex_37.Thm_Formalism_MainNotions_ColumnSystems_Pf_poly_lower_bound_delta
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
theorem _root_.solution {b' d ε t P c A La k g be : ℝ} (hb : 0 < b') (hP0 : 0 < P) (hε0 : 0 ≤ ε) (h40 : 40 * ε ≤ d)
    (hd0 : 0 ≤ d) (hd6 : d < 1 / 6) (htb : t * (1 + 2 * d) < b') (hcap : P * c ≤ t + ε * b')
    (hg : b' * (1 - be) ≤ g) (hbe : be ≤ d / 2 - 18 * ε) (hkP : k * P ≤ ε * b') (hlow : g - k * P < A * P)
    (hLk : La / k ≤ ε) : c + La * A / k ≤ A * (1 - d / 4) := by
  have hAP : b' * (1 - d / 2 + 17 * ε) < A * P := by
    have a : b' * be ≤ b' * (d / 2 - 18 * ε) := mul_le_mul_of_nonneg_left hbe hb.le
    have e : b' * (1 - d / 2 + 17 * ε) = b' - b' * (d / 2 - 18 * ε) - ε * b' := by ring
    have e' : b' * (1 - be) = b' - b' * be := by ring
    rw [e]
    rw [e'] at hg
    linarith
  have hu0 : 0 ≤ 1 - d / 2 + 17 * ε := by linarith
  have hv0 : 0 < 1 - d / 4 - ε := by linarith
  have hpoly : 1 ≤ (1 + 2 * d) * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε) := by
    have a1 := poly_upper_bound_delta hε0 h40 hd6
    have a2 := poly_lower_bound_delta hd0 hd6
    have : (1 + 2 * d) * ((1 - d / 2) * (1 - d / 4)) ≤
        (1 + 2 * d) * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε) :=
      mul_le_mul_of_nonneg_left a1 (by linarith)
    linarith
  have htlt : t < b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε) := by
    have a1 : b' * 1 ≤ b' * ((1 + 2 * d) * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε)) :=
      mul_le_mul_of_nonneg_left hpoly hb.le
    have a2 : t * (1 + 2 * d) < b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε) * (1 + 2 * d) := by
      calc t * (1 + 2 * d) < b' := htb
        _ = b' * 1 := (mul_one _).symm
        _ ≤ b' * ((1 + 2 * d) * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε)) := a1
        _ = b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε) * (1 + 2 * d) := by ring
    exact lt_of_mul_lt_mul_right a2 (by linarith)
  have hPc : P * c < b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε)) := by
    have e : b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) - ε) =
        b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε)) - ε * b' := by ring
    rw [e] at htlt
    linarith
  have hAP0 : 0 ≤ A * P := le_trans (mul_nonneg hb.le hu0) hAP.le
  have hfin : P * (c + La * A / k) ≤ P * (A * (1 - d / 4)) := by
    have a1 : P * (La * A / k) = La / k * (A * P) := by ring
    have a2 : La / k * (A * P) ≤ ε * (A * P) := mul_le_mul_of_nonneg_right hLk hAP0
    have a3 : b' * (1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) ≤ A * P * (1 - d / 4 - ε) :=
      mul_le_mul_of_nonneg_right hAP.le hv0.le
    have e2 : A * P * (1 - d / 4 - ε) + ε * (A * P) = P * (A * (1 - d / 4)) := by ring
    have e3 : b' * (1 - d / 2 + 17 * ε) * (1 - d / 4 - ε) = b' * ((1 - d / 2 + 17 * ε) * (1 - d / 4 - ε)) := by ring
    rw [mul_add, a1, ← e2]
    rw [e3] at a3
    linarith
  exact le_of_mul_le_mul_left hfin hP0
end Formalism.MainNotions.ColumnSystems.Pf
