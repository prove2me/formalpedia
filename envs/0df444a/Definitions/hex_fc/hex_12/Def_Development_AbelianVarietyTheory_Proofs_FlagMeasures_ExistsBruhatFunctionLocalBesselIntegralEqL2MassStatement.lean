-- Prove2me | Definitions.hex_fc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBruhatFunctionLocalBesselIntegralEqL2MassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBruhatFunctionLocalBesselIntegralEqL2MassStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:09:11.274849+00:00
-- url     : https://prove2.me/theorems/fc126bd8-bf19-53ca-a953-70148fa9052d
-- title:
--   Exists Bruhat Function Local Bessel Integral Eq L2 Mass Statement
-- statement:
--   Definitions and structural lemmas for Exists Bruhat Function Local Bessel Integral Eq L2 Mass Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBruhatFunctionLocalBesselIntegralEqL2MassStatement.lean

import Mathlib
import Definitions.hex_c8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBruhatFunctionLocalBesselIntegralEqL2Mass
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


