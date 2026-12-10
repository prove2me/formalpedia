-- Prove2me | Definitions.hex_fd.hex_87.Def_Development_AutomorphicArithmetic_DivisorFrames_StdFstActOOfMemStabilizer
-- name    : Development_AutomorphicArithmetic_DivisorFrames_StdFstActOOfMemStabilizer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T13:56:16.616807+00:00
-- url     : https://prove2.me/theorems/fd8760de-8f03-507c-8e91-510993fe9706
-- title:
--   Std Fst Act OOf Mem Stabilizer
-- statement:
--   Definitions and structural lemmas for Std Fst Act OOf Mem Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/StdFstActOOfMemStabilizer.lean

import Mathlib
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace UpperTheory.standardActionStabilizer
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
end UpperTheory.standardActionStabilizer


