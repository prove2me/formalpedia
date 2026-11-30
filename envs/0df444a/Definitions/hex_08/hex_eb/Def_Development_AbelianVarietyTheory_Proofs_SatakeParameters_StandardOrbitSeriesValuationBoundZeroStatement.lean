-- Prove2me | Definitions.hex_08.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZeroStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:30.482199+00:00
-- url     : https://prove2.me/theorems/08eb6b56-15fa-50b0-9051-efffd0acb3e4
-- title:
--   Standard Orbit Series Valuation Bound Zero Statement
-- statement:
--   Definitions and structural lemmas for Standard Orbit Series Valuation Bound Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardOrbitSeriesValuationBoundZeroStatement.lean

import Mathlib
import Definitions.hex_81.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZero
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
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
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)


