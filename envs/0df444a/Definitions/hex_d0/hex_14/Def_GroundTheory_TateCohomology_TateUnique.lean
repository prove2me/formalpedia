-- Prove2me | Definitions.hex_d0.hex_14.Def_GroundTheory_TateCohomology_TateUnique
-- name    : GroundTheory_TateCohomology_TateUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-25T01:17:15.74555+00:00
-- url     : https://prove2.me/theorems/d014e000-be36-4152-9fa8-4634d9209c1c
-- title:
--   Tate Unique
-- statement:
--   Definitions and structural lemmas for Tate Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateUnique.lean

import Mathlib
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
end GroundTheory.GroupCoh


