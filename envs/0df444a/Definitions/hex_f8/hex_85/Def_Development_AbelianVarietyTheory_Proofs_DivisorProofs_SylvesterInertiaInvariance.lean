-- Prove2me | Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SylvesterInertiaInvariance
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SylvesterInertiaInvariance
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:46:02.146132+00:00
-- url     : https://prove2.me/theorems/f885ca9d-c9a2-4799-8bdb-c72d9dbd280c
-- title:
--   Sylvester Inertia Invariance
-- statement:
--   Definitions and structural lemmas for Sylvester Inertia Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SylvesterInertiaInvariance.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HopfOrderScalarExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
namespace GlobalTheory.SigCong
end GlobalTheory.SigCong


