-- Prove2me | Definitions.hex_1d.hex_a8.Def_GroundTheory_GlobalFields_SecondInequality_PrimeDegree
-- name    : GroundTheory_GlobalFields_SecondInequality_PrimeDegree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:23.98151+00:00
-- url     : https://prove2.me/theorems/1da8f654-63be-53e3-b77f-73d5097ff085
-- title:
--   Prime Degree
-- statement:
--   Definitions and structural lemmas for Prime Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/PrimeDegree.lean

import Mathlib
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField Module Polynomial IntermediateField
universe u
section PrimeDegree
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end PrimeDegree
end GroundTheory.Global


