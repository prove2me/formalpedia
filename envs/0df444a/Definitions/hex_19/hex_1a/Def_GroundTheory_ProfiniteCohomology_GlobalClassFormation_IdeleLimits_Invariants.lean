-- Prove2me | Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:54.943813+00:00
-- url     : https://prove2.me/theorems/191af2fa-1168-52fc-800b-c21c7fabdc35
-- title:
--   Invariants
-- statement:
--   Definitions and structural lemmas for Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Invariants.lean

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleLimit
open FiniteSubfield
end IdeleLimit
end
end GroundTheory.ProfCoh


