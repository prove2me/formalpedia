-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.continuous_uMat_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:58:53.814544+00:00
-- url     : https://prove2.me/submissions/141ee8a9-de3e-4be1-a6c9-6cdab35e13eb

import Mathlib
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Definitions.hex_7a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_Closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (I : AutInst) (v : InfinitePlace I.F) :
    Continuous fun s : I.Ginf => uMat (s v) := by
  first
  | exact Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply v))
  | fun_prop
  | continuity
end Formalism.L2.SG.Pf.MeasInfW
