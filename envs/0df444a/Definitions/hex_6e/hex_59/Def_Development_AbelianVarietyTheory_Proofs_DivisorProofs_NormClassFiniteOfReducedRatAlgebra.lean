-- Prove2me | Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebra
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:30:22.979825+00:00
-- url     : https://prove2.me/theorems/6e5907a1-64ff-447f-bdd9-be45193f0285
-- title:
--   Norm Class Finite Of Reduced Rat Algebra
-- statement:
--   Definitions and structural lemmas for Norm Class Finite Of Reduced Rat Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormClassFiniteOfReducedRatAlgebra.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
namespace GlobalTheory
namespace ReducedInvolutionNormClass
variable {E : Type} [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]
variable [IsReduced E]
end ReducedInvolutionNormClass
end GlobalTheory


