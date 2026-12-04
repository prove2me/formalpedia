-- Prove2me | Definitions.hex_15.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetRepresentativesMulInvIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetRepresentativesMulInvIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:10:48.7196+00:00
-- url     : https://prove2.me/theorems/151f1cdf-d01e-503a-b844-f7c4e7a4c941
-- title:
--   Exists Finset Representatives Mul Inv Integral
-- statement:
--   Definitions and structural lemmas for Exists Finset Representatives Mul Inv Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFinsetRepresentativesMulInvIntegral.lean

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory.Hk3.HoweDuality.Reps
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.HoweDuality.Reps


