-- Prove2me | Definitions.hex_ce.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:40.703698+00:00
-- url     : https://prove2.me/theorems/cea94088-d776-4cf3-afb7-ae851d18f06a
-- title:
--   Piola Identity Adjugate Divergence Free
-- statement:
--   Definitions and structural lemmas for Piola Identity Adjugate Divergence Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityAdjugateDivergenceFree.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PiolaAlg
open Finset Matrix
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
end GlobalTheory.PiolaAlg


