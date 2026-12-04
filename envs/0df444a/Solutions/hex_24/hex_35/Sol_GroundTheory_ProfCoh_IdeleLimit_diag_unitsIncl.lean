-- Prove2me | solution 1 for GroundTheory.ProfCoh.IdeleLimit.diag_unitsIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:32.103225+00:00
-- url     : https://prove2.me/submissions/6952fc58-0866-4806-9d82-6eb8bdb32c71

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
namespace GroundTheory.ProfCoh.IdeleLimit
theorem _root_.solution (F : FiniteSubfield) (u : F.1ˣ) : diag (unitsIncl F u) = diagOf F u :=
  diagFun_unitsIncl F u
end GroundTheory.ProfCoh.IdeleLimit
