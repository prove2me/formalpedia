-- Prove2me | Definitions.hex_c2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechNerveBaseChangeIsPullback
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:24:00.477468+00:00
-- url     : https://prove2.me/theorems/c2b30aa3-a66c-5d86-be2c-eb66c4b8ce2f
-- title:
--   Etale Cech Nerve Base Change Is Pullback
-- statement:
--   Definitions and structural lemmas for Etale Cech Nerve Base Change Is Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechNerveBaseChangeIsPullback.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace GlobalTheory.CechBC
universe v u
end GlobalTheory.CechBC


