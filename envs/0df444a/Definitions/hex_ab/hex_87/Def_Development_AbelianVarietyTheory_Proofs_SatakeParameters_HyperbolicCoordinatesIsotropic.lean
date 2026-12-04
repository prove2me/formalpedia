-- Prove2me | Definitions.hex_ab.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIsotropic
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesIsotropic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:40:22.590527+00:00
-- url     : https://prove2.me/theorems/ab878dca-bb9f-527d-9369-e6b8a2fc8c91
-- title:
--   Hyperbolic Coordinates Isotropic
-- statement:
--   Definitions and structural lemmas for Hyperbolic Coordinates Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicCoordinatesIsotropic.lean

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
namespace GlobalTheory.KerStd.HypCoord
end GlobalTheory.KerStd.HypCoord


