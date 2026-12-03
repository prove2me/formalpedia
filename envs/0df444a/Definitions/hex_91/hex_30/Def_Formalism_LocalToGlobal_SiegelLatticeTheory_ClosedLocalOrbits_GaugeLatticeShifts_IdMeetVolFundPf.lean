-- Prove2me | Definitions.hex_91.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolFundPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolFundPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:26:20.638096+00:00
-- url     : https://prove2.me/theorems/9130acd3-2ad2-5897-9d06-5d5e0e4daf5a
-- title:
--   Id Meet Vol Fund Pf
-- statement:
--   Definitions and structural lemmas for Id Meet Vol Fund Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolFundPf.lean

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
section Gen
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Gen
end Formalism.L2.SG.Pf.IdMeet


