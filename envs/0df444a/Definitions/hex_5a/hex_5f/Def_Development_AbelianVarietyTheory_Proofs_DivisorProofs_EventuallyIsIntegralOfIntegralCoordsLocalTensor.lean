-- Prove2me | Definitions.hex_5a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralOfIntegralCoordsLocalTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralOfIntegralCoordsLocalTensor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:11.017866+00:00
-- url     : https://prove2.me/theorems/5a5f3b65-0ca0-5f98-ba39-4eb217cc5161
-- title:
--   Eventually Is Integral Of Integral Coords Local Tensor
-- statement:
--   Definitions and structural lemmas for Eventually Is Integral Of Integral Coords Local Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralOfIntegralCoordsLocalTensor.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.FinClsLoc
open IsDedekindDomain
end GlobalTheory.FinClsLoc


