-- Prove2me | Definitions.hex_b7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairScalarIsomorphicEquivalence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairScalarIsomorphicEquivalence
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:22.642565+00:00
-- url     : https://prove2.me/theorems/b71da77d-c2a2-5cf0-961a-9bd36a6d9ac6
-- title:
--   Kottwitz Pair Scalar Isomorphic Equivalence
-- statement:
--   Definitions and structural lemmas for Kottwitz Pair Scalar Isomorphic Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairScalarIsomorphicEquivalence.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory.LKMid.Pair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
end GlobalTheory.LKMid.Pair


