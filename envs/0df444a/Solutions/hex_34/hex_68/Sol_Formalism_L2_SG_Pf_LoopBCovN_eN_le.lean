-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBCovN.eN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:57.281567+00:00
-- url     : https://prove2.me/submissions/cd8c29bd-8732-4ade-8342-efd63a914011

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBCovN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LoopBCovN
theorem _root_.solution (D : D7) : eN D ≤ (D.R.m : ℝ) ^ 2 / 2 := by
  unfold eN
  have h : (D.R.rS : ℝ) ≤ (D.R.m : ℝ) / 2 := by
    have : 2 * D.R.rS ≤ D.R.m := by unfold Formalism.BasicNotions.Ranks.rS; omega
    have : (2 * D.R.rS : ℝ) ≤ D.R.m := by exact_mod_cast this
    linarith
  have h0 : (0 : ℝ) ≤ D.R.rS := by positivity
  have hm : (1 : ℝ) ≤ D.R.m := by have := D.R.two_le_m; exact_mod_cast (by omega : 1 ≤ D.R.m)
  nlinarith
end Formalism.L2.SG.Pf.LoopBCovN
