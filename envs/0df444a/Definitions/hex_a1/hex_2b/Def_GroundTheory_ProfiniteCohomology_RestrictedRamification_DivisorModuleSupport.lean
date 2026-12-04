-- Prove2me | Definitions.hex_a1.hex_2b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModuleSupport
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModuleSupport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:14:25.140219+00:00
-- url     : https://prove2.me/theorems/a12b9f3c-b234-5803-ab3b-e0fb2046a643
-- title:
--   Divisor Module Support
-- statement:
--   Definitions and structural lemmas for Divisor Module Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/DivisorModuleSupport.lean

import Mathlib
import Definitions.hex_c7.hex_2e.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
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
open CategoryTheory
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {I : Type} {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  (φ : ∀ i, H i →* G) (hφ : ∀ i, Continuous (φ i)) (A : Type) [AddCommGroup A]
end
end GroundTheory.ProfCoh


