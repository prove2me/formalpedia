-- Prove2me | Definitions.hex_19.hex_43.Def_Development_AutomorphicArithmetic_TeichmullerLogarithm_LogQuot
-- name    : Development_AutomorphicArithmetic_TeichmullerLogarithm_LogQuot
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:03:36.302637+00:00
-- url     : https://prove2.me/theorems/1943a654-2e37-53f0-856d-6acc7c4eb3f3
-- title:
--   Log Quot
-- statement:
--   Definitions and structural lemmas for Log Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TeichmullerLogarithm/LogQuot.lean

import Mathlib
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_fe.hex_08.Def_Development_AutomorphicArithmetic_TeichmullerLogarithm_CyclotomicPowSubOneNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal Reformulated.AutPerF
universe u
namespace UpperTheory.RingBr
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
end UpperTheory.RingBr


