-- Prove2me | Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundStandardSeriesInertPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrbitBoundStandardSeriesInertPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:17.430475+00:00
-- url     : https://prove2.me/theorems/054cc9ac-7f0d-5b16-8403-ab7622ff6c5e
-- title:
--   Orbit Bound Standard Series Inert Places
-- statement:
--   Definitions and structural lemmas for Orbit Bound Standard Series Inert Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrbitBoundStandardSeriesInertPlaces.lean

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Definitions.hex_08.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardOrbitSeriesValuationBoundZeroStatement
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeOrbitGainWithoutOperatorStatement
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
namespace GlobalTheory.OrbitBoundStdRec
end GlobalTheory.OrbitBoundStdRec


