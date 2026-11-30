-- Prove2me | Definitions.hex_fe.hex_08.Def_Development_AutomorphicArithmetic_TeichmullerLogarithm_CyclotomicPowSubOneNilpotent
-- name    : Development_AutomorphicArithmetic_TeichmullerLogarithm_CyclotomicPowSubOneNilpotent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:51:05.306814+00:00
-- url     : https://prove2.me/theorems/fe081236-302f-40e9-9dd8-3085476f6728
-- title:
--   Cyclotomic Pow Sub One Nilpotent
-- statement:
--   Definitions and structural lemmas for Cyclotomic Pow Sub One Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TeichmullerLogarithm/CyclotomicPowSubOneNilpotent.lean

import Mathlib
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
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
end UpperTheory.RingBr


