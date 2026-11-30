-- Prove2me | Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
-- name    : GroundTheory_PAdicHodge_WAFracGlue
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T20:25:41.016327+00:00
-- url     : https://prove2.me/theorems/a58c8622-fd63-5098-b027-53a551993948
-- title:
--   WAFrac Glue
-- statement:
--   Definitions and structural lemmas for WAFrac Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGlue.lean

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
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
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


