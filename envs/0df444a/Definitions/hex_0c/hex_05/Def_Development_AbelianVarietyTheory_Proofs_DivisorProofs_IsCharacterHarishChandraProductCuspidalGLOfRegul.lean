-- Prove2me | Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:49:27.566556+00:00
-- url     : https://prove2.me/theorems/0c05aee2-8212-5b80-9daa-2352322784f5
-- title:
--   Is Character Harish Chandra Product Cuspidal GLOf Regul
-- statement:
--   Definitions and structural lemmas for Is Character Harish Chandra Product Cuspidal GLOf Regul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCharacterHarishChandraProductCuspidalGLOfRegul.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacterStatement
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLIsCharacterNormOneOfRegularStatement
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


