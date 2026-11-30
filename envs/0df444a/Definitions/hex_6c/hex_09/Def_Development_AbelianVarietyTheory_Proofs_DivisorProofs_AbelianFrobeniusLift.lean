-- Prove2me | Definitions.hex_6c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianFrobeniusLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianFrobeniusLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:49:48.034176+00:00
-- url     : https://prove2.me/theorems/6c09cc7d-47b2-5c33-bb44-497e446824fb
-- title:
--   Abelian Frobenius Lift
-- statement:
--   Definitions and structural lemmas for Abelian Frobenius Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianFrobeniusLift.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGLStatement
import Definitions.hex_eb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjOfIsConjGlFieldExtensionInclusionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
namespace GlobalTheory.Shin
end GlobalTheory.Shin


