-- Prove2me | Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaTauOrthonormalBasisSumCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaTauOrthonormalBasisSumCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:54.228986+00:00
-- url     : https://prove2.me/theorems/62b6dd68-f15e-564d-bc67-95b9441e475d
-- title:
--   Lambda Tau Orthonormal Basis Sum Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Lambda Tau Orthonormal Basis Sum Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaTauOrthonormalBasisSumCoordinatesStatement.lean

import Mathlib
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaTauOrthonormalBasisSumCoordinates
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)


