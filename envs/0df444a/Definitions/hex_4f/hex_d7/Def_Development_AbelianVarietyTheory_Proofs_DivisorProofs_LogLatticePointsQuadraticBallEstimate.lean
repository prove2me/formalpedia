-- Prove2me | Definitions.hex_4f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLatticePointsQuadraticBallEstimate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLatticePointsQuadraticBallEstimate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:54.919197+00:00
-- url     : https://prove2.me/theorems/4fd77e4e-fba5-5013-99e5-67631f31b8cc
-- title:
--   Log Lattice Points Quadratic Ball Estimate
-- statement:
--   Definitions and structural lemmas for Log Lattice Points Quadratic Ball Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLatticePointsQuadraticBallEstimate.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
import Definitions.hex_75.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntNearOfClosureShort
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeSumSqBallPosLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


