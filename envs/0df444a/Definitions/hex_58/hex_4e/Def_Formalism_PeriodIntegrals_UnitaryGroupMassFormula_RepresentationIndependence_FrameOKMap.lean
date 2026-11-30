-- Prove2me | Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:29:40.511836+00:00
-- url     : https://prove2.me/theorems/584e3719-05db-564e-96ef-6ab30913aec5
-- title:
--   Frame OKMap
-- statement:
--   Definitions and structural lemmas for Frame OKMap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/FrameOKMap.lean

import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end PI.RepsIndep.Tr
namespace PI.RepsIndep
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.RepsIndep


