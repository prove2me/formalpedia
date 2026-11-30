-- Prove2me | Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
-- name    : GroundTheory_PAdicHodge_ExtRobbaLimit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:08.074963+00:00
-- url     : https://prove2.me/theorems/4cee5f2c-1964-5a30-96d1-ec203647489e
-- title:
--   Ext Robba Limit
-- statement:
--   Definitions and structural lemmas for Ext Robba Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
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
open Laurent Filter Topology
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [CompleteSpace L]
def coeffLim (x : ℕ → Γ) : Γ := T.ofCoeff fun m => limUnder atTop fun k => T.coeff (x k) m
end TeichLift
end GroundTheory.PAdicHodge


