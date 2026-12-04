-- Prove2me | Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
-- name    : GroundTheory_PAdicHodge_ExtRobbaTrivialSB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:26:44.01148+00:00
-- url     : https://prove2.me/theorems/d97d0281-3643-5240-b248-00cd87785fc7
-- title:
--   Ext Robba Trivial SB
-- statement:
--   Definitions and structural lemmas for Ext Robba Trivial SB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialSB.lean

import Mathlib
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Theorems.hex_82.hex_dc.Thm_GroundTheory_PAdicHodge_TeichLift_isBezout_robbaTilde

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
namespace TeichLift
open Module PhiModule
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
  [CompleteSpace L] [IsAlgClosed L]
instance instIsBezoutRobbaTilde : IsBezout T.RobbaTilde := T.isBezout_robbaTilde
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


