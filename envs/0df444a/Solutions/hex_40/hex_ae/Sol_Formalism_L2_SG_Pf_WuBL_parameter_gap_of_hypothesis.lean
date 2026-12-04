-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuBL.parameter_gap_of_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:29.168653+00:00
-- url     : https://prove2.me/submissions/ec40a258-1d03-4be5-995d-8ea2a799992a

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBLGapPf
import Theorems.hex_c5.hex_c9.Thm_Formalism_L2_SG_Pf_WuBL_gapAtLeast_of
import Theorems.hex_2d.hex_70.Thm_Formalism_L2_SG_Pf_WuBL_gapOK_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuBL
namespace Formalism.L2.SG.Pf.WuBL
theorem _root_.solution : GapOfHyp := by
  intro D hD τ
  exact ⟨16 * (D.R.r : ℝ) ^ 19, gapAtLeast_of D.R (D.hc τ) (hD.2 τ), gapOK_of D.R hD.1⟩
end Formalism.L2.SG.Pf.WuBL
