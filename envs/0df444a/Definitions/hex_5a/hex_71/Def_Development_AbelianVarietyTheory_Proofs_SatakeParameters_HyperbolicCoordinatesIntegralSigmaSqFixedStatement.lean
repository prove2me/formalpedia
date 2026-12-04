-- Prove2me | Definitions.hex_5a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixedStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:03:03.18595+00:00
-- url     : https://prove2.me/theorems/5a71fcb5-1dc8-5461-a63d-028e7a1414ea
-- title:
--   Hyperbolic Coordinates Integral Sigma Sq Fixed Statement
-- statement:
--   Definitions and structural lemmas for Hyperbolic Coordinates Integral Sigma Sq Fixed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesIntegralSigmaSqFixedStatement.lean

import Mathlib
import Definitions.hex_c3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIntegralSigmaSqFixed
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


