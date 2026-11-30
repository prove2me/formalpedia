-- Prove2me | Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:04:54.410064+00:00
-- url     : https://prove2.me/theorems/3be41b6b-7b37-56f5-acfc-64b926229395
-- title:
--   Unimodular
-- statement:
--   Definitions and structural lemmas for Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
end RightCosetSpace
namespace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Reduction
end
end GroundTheory.Automorphic


