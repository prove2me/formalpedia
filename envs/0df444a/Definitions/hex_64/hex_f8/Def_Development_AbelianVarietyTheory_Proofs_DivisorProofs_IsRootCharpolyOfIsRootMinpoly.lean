-- Prove2me | Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:31:47.116802+00:00
-- url     : https://prove2.me/theorems/64f80f54-e298-4a83-b7e3-5bdba92ad899
-- title:
--   Is Root Charpoly Of Is Root Minpoly
-- statement:
--   Definitions and structural lemmas for Is Root Charpoly Of Is Root Minpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRootCharpolyOfIsRootMinpoly.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.SumScalarVanishing
section
variable {F C E : Type} [Field F] [Ring C] [Algebra F C] [Field E] [Algebra F E]
end
end GlobalTheory.SumScalarVanishing


