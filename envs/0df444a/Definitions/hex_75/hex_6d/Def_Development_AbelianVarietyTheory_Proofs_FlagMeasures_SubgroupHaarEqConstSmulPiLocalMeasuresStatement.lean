-- Prove2me | Definitions.hex_75.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubgroupHaarEqConstSmulPiLocalMeasuresStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubgroupHaarEqConstSmulPiLocalMeasuresStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:45.995011+00:00
-- url     : https://prove2.me/theorems/756dcf70-cbaf-5c48-84de-84f3113ad641
-- title:
--   Subgroup Haar Eq Const Smul Pi Local Measures Statement
-- statement:
--   Definitions and structural lemmas for Subgroup Haar Eq Const Smul Pi Local Measures Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SubgroupHaarEqConstSmulPiLocalMeasuresStatement.lean

import Mathlib
import Definitions.hex_fa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubgroupHaarEqConstSmulPiLocalMeasures
import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.AmpWinLoc


