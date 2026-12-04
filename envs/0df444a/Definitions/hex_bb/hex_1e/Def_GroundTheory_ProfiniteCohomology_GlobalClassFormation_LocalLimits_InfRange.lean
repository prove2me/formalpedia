-- Prove2me | Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:36:05.511519+00:00
-- url     : https://prove2.me/theorems/bb1e9992-90ad-585a-b3a3-ff1e0e08836c
-- title:
--   Inf Range
-- statement:
--   Definitions and structural lemmas for Inf Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfRange.lean

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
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
open NumberField GroundTheory.Global FiniteSubfield
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
section Level
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
end Level
end
end GroundTheory.ProfCoh


