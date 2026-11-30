-- Prove2me | Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
-- name    : GroundTheory_PAdicHodge_ExtRobbaFixedUnif
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:49.318212+00:00
-- url     : https://prove2.me/theorems/cc7307a8-7d56-407f-935a-6ac33532bce1
-- title:
--   Ext Robba Fixed Unif
-- statement:
--   Definitions and structural lemmas for Ext Robba Fixed Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedUnif.lean

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace TeichFrob
variable {T} (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


