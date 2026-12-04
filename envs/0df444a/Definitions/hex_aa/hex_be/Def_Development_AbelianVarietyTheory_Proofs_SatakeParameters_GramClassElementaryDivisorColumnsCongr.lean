-- Prove2me | Definitions.hex_aa.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassElementaryDivisorColumnsCongr
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassElementaryDivisorColumnsCongr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:51:22.330669+00:00
-- url     : https://prove2.me/theorems/aabe8559-3223-53ae-b8b1-398f6e7200e4
-- title:
--   Gram Class Elementary Divisor Columns Congr
-- statement:
--   Definitions and structural lemmas for Gram Class Elementary Divisor Columns Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GramClassElementaryDivisorColumnsCongr.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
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
namespace GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.IntWitt
end


