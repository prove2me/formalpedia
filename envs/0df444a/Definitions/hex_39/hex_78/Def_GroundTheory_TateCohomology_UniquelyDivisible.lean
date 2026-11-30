-- Prove2me | Definitions.hex_39.hex_78.Def_GroundTheory_TateCohomology_UniquelyDivisible
-- name    : GroundTheory_TateCohomology_UniquelyDivisible
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T06:00:09.034891+00:00
-- url     : https://prove2.me/theorems/39785ce2-3b5e-4bf5-8cd8-ada47adea782
-- title:
--   Uniquely Divisible
-- statement:
--   Definitions and structural lemmas for Uniquely Divisible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/UniquelyDivisible.lean

import Mathlib
import Definitions.hex_fc.hex_c0.Def_GroundTheory_TateCohomology_Induced
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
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
section UniquelyDivisible
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
end UniquelyDivisible
section Rat
variable {G : Type} [Group G] [Fintype G]
end Rat
end GroundTheory.GroupCoh


