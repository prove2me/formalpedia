-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restMatchUp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:48:43.353824+00:00
-- url     : https://prove2.me/submissions/b2df12f6-1056-4e2a-b67d-b6f1a429a4cb

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_7b.hex_38.Thm_Formalism_MainNotions_ColumnSystems_Pf_srcInjAt
import Theorems.hex_c8.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_levFactsAt_of
import Theorems.hex_f6.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_matchUp_of
import Theorems.hex_e5.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_of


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
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hR : RestFirstRows) : RestMatchUp := by
  unfold RestFirstRows TransportedAlt at hR
  unfold RestMatchUp TransportedAlt
  intro Cc hCc
  obtain ⟨U0, hU0, hR0⟩ := hR Cc hCc
  refine ⟨max U0 1, lt_max_of_lt_right one_pos, fun C0 hC0 => ?_⟩
  obtain ⟨U1, hU1, hR1⟩ := hR0 C0 (le_trans (le_max_left _ _) hC0)
  refine ⟨max U1 1, lt_max_of_lt_right one_pos, fun CE1 CE2 Cm h1 h2 h3 => ?_⟩
  obtain ⟨U2, hU2, hR2⟩ := hR1 CE1 CE2 Cm (le_trans (le_max_left _ _) h1) (le_trans (le_max_left _ _) h2)
    (le_trans (le_max_left _ _) h3)
  refine ⟨max U2 (T2 CE1 CE2 Cc 1), lt_max_of_lt_left hU2, fun CYb Cde Ck CD Cb t1 t2 t3 t4 t5 => ?_⟩
  have hrows := hR2 CYb Cde Ck CD Cb (le_trans (le_max_left _ _) t1) (le_trans (le_max_left _ _) t2)
    (le_trans (le_max_left _ _) t3) (le_trans (le_max_left _ _) t4) (le_trans (le_max_left _ _) t5)
  exact matchUp_of (levFactsAt_of (H := 1) (fun X hD hI hc => std_of hCc (le_trans (le_max_right _ _) hC0)
    (le_trans (le_max_right _ _) h1) (le_trans (le_max_right _ _) h2) le_rfl
    (le_trans (le_max_right _ _) t1) (le_trans (le_max_right _ _) t2) (le_trans (le_max_right _ _) t3)
    (le_trans (le_max_right _ _) t4) (le_trans (le_max_right _ _) t5) hD hI hc) hrows) srcInjAt
end Formalism.MainNotions.ColumnSystems.Pf
