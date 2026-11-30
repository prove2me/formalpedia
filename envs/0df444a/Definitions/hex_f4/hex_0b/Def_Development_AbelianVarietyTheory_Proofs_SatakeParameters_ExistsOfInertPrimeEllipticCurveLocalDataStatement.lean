-- Prove2me | Definitions.hex_f4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfInertPrimeEllipticCurveLocalDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfInertPrimeEllipticCurveLocalDataStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:14:37.883439+00:00
-- url     : https://prove2.me/theorems/f40b05fb-8213-5ad9-8c1d-0f3af7d0e5f6
-- title:
--   Exists Of Inert Prime Elliptic Curve Local Data Statement
-- statement:
--   Definitions and structural lemmas for Exists Of Inert Prime Elliptic Curve Local Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOfInertPrimeEllipticCurveLocalDataStatement.lean

import Mathlib
import Definitions.hex_c9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfInertPrimeEllipticCurveLocalData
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


