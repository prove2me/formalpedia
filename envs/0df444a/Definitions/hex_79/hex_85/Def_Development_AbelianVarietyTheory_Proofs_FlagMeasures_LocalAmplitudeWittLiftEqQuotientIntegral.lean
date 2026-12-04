-- Prove2me | Definitions.hex_79.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAmplitudeWittLiftEqQuotientIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAmplitudeWittLiftEqQuotientIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:28:24.638662+00:00
-- url     : https://prove2.me/theorems/7985dac1-2618-5511-85c7-8af9d9133459
-- title:
--   Local Amplitude Witt Lift Eq Quotient Integral
-- statement:
--   Definitions and structural lemmas for Local Amplitude Witt Lift Eq Quotient Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalAmplitudeWittLiftEqQuotientIntegral.lean

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_fa.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqAmplitudeDoubleCosetInvariantStatement
import Definitions.hex_71.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointTermAndLiftSameRealDoubleCosetStatement
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalRealDataFunctionsEquivariantContinuousStatement
import Definitions.hex_40.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientMeasureBesselModelOfLocalQuotientStatement
import Definitions.hex_54.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RMeasExAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AmpLoc
end GlobalTheory.AmpLoc


