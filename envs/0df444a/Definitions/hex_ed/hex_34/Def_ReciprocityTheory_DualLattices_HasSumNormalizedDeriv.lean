-- Prove2me | Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
-- name    : ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:05.976368+00:00
-- url     : https://prove2.me/theorems/ed34acde-d73c-4c68-be94-a0e9abe17496
-- title:
--   Has Sum Normalized Deriv
-- statement:
--   Definitions and structural lemmas for Has Sum Normalized Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasSumNormalizedDeriv.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Function
open scoped Real Manifold Topology
namespace ReciprocityTheory.PGsh
local notation "𝕢" => Periodic.qParam
end ReciprocityTheory.PGsh


