-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.thetaZero_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:33:52.794065+00:00
-- url     : https://prove2.me/submissions/1ffa51bf-3513-437f-adbc-c83c96a3cf54

import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.BasicNotions.Examples₂ NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) [∀ μ j, Subsingleton (D.what₂.Mult μ j)] : (thetaZero D).TieIo :=
  fun μ j _ y x => by
    rw [Subsingleton.elim x 0, inner_zero_right]
    exact mul_zero _
end Formalism.MainNotions.Inhab
