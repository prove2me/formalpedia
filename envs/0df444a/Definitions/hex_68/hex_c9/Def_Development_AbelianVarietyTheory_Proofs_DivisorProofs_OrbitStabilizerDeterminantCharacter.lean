-- Prove2me | Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitStabilizerDeterminantCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitStabilizerDeterminantCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:48:43.270374+00:00
-- url     : https://prove2.me/theorems/68c9dff8-5cb3-5e8c-98e0-736b914c3fdb
-- title:
--   Orbit Stabilizer Determinant Character
-- statement:
--   Definitions and structural lemmas for Orbit Stabilizer Determinant Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitStabilizerDeterminantCharacter.lean

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.StabPair
end GlobalTheory.StabPair


