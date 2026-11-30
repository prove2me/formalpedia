-- Prove2me | Definitions.hex_44.hex_a0.Def_GroundTheory_PAdicHodge_PerfectoidCharP
-- name    : GroundTheory_PAdicHodge_PerfectoidCharP
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T07:48:01.260118+00:00
-- url     : https://prove2.me/theorems/44a09f54-6914-4380-a680-6edbda449f45
-- title:
--   Perfectoid Char P
-- statement:
--   Definitions and structural lemmas for Perfectoid Char P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PerfectoidCharP.lean

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
end IsPerfectoidField
end GroundTheory.PAdicHodge


