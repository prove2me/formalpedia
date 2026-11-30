-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.isTopologicalRing_tAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:32.965922+00:00
-- url     : https://prove2.me/submissions/c30a1f68-c465-42cf-b2d1-8452865260d2

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution : @IsTopologicalRing (AEf I) (tAf I) _ :=
  RingFilterBasis.isTopologicalRing _
end PI.IwaMeasEx.AfT
