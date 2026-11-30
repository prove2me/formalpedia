-- Prove2me | solution 1 for GroundTheory.Automorphic.mem_expChartUnits_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:34.822988+00:00
-- url     : https://prove2.me/submissions/3cd7e07a-40ff-43cf-a7ce-4e5fe84e5a2a

import Mathlib
import Definitions.hex_98.hex_5a.Def_GroundTheory_AutomorphicForms_RealGroupsLie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open NormedSpace Set
set_option linter.unusedSectionVars false
variable (𝕂 : Type*) [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
local notation "𝔢" => expPartialHomeomorph 𝕂 𝔸
namespace GroundTheory.Automorphic
theorem _root_.solution (g : 𝔸ˣ) : g ∈ (expChartUnits 𝕂 g).source := by
  show ((g⁻¹ * g : 𝔸ˣ) : 𝔸) ∈ (𝔢).target
  simpa using one_mem_expPartialHomeomorph_target 𝕂 𝔸
end GroundTheory.Automorphic
