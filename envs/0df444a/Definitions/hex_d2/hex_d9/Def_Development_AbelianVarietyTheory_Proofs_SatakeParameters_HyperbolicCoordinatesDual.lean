-- Prove2me | Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDual
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDual
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:40:33.412484+00:00
-- url     : https://prove2.me/theorems/d2d951cb-aa0c-5964-a321-e2823072aebc
-- title:
--   Hyperbolic Coordinates Dual
-- statement:
--   Definitions and structural lemmas for Hyperbolic Coordinates Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesDual.lean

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
namespace GlobalTheory.KerStd.HypCoord
end GlobalTheory.KerStd.HypCoord


