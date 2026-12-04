-- Prove2me | Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissibleStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:25:43.334489+00:00
-- url     : https://prove2.me/theorems/06a1ba70-ff39-593c-b9ee-83f105baae57
-- title:
--   B0 Standard Series Admissible Statement
-- statement:
--   Definitions and structural lemmas for B0 Standard Series Admissible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/B0StandardSeriesAdmissibleStatement.lean

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_B0StandardSeriesAdmissible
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


