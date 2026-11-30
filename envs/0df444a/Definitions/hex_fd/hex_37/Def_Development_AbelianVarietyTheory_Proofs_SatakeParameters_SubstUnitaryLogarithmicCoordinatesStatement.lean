-- Prove2me | Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstUnitaryLogarithmicCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstUnitaryLogarithmicCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:24.983244+00:00
-- url     : https://prove2.me/theorems/fd37ae0c-3c1e-56b1-a7d9-afa8b5ce2ffd
-- title:
--   Subst Unitary Logarithmic Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Subst Unitary Logarithmic Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubstUnitaryLogarithmicCoordinatesStatement.lean

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstUnitaryLogarithmicCoordinates
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)


