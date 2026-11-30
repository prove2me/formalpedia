-- Prove2me | Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:46:33.42606+00:00
-- url     : https://prove2.me/theorems/fec0ee4c-4ff3-5114-96d3-6d9ce780a710
-- title:
--   Level Defs
-- statement:
--   Definitions and structural lemmas for Level Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelDefs.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open GroundTheory.Global NumberField
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
noncomputable abbrev ideleClassRep : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)
variable {K L}
end GroundTheory.ProfCoh


