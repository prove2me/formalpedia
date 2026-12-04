-- Prove2me | Definitions.hex_20.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralSkewHermitianLiftModUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralSkewHermitianLiftModUniformizer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:18:41.999353+00:00
-- url     : https://prove2.me/theorems/20075430-389e-5ad0-b362-2aef5fbd1088
-- title:
--   Exists Integral Skew Hermitian Lift Mod Uniformizer
-- statement:
--   Definitions and structural lemmas for Exists Integral Skew Hermitian Lift Mod Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralSkewHermitianLiftModUniformizer.lean

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace GlobalTheory.Hk3.SkewLift
open GlobalTheory.Hk3.CayleyPhase GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L]
end GlobalTheory.Hk3.SkewLift


