-- Prove2me | Definitions.hex_40.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientMeasureBesselModelOfLocalQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientMeasureBesselModelOfLocalQuotientStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:37:18.586658+00:00
-- url     : https://prove2.me/theorems/40de597e-73f1-5bc9-a2f0-a0675e2d791c
-- title:
--   Quotient Measure Bessel Model Of Local Quotient Statement
-- statement:
--   Definitions and structural lemmas for Quotient Measure Bessel Model Of Local Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientMeasureBesselModelOfLocalQuotientStatement.lean

import Mathlib
import Definitions.hex_62.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientMeasureBesselModelOfLocalQuotient
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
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


