-- Prove2me | Definitions.hex_d5.hex_b4.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ApplySubrepresentationCongr
-- name    : GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ApplySubrepresentationCongr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:09.492869+00:00
-- url     : https://prove2.me/theorems/d5b4a6f7-7e40-500e-b4e3-455efd4d88aa
-- title:
--   Apply Subrepresentation Congr
-- statement:
--   Definitions and structural lemmas for Apply Subrepresentation Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ApplySubrepresentationCongr.lean

import Mathlib
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Definitions.hex_d6.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PowDefs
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
universe u w
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] {R : Type w} [CommMonoid R]
namespace IsMultiplicativeOn
variable {P : ℕ → Prop} {χ : (A : Rep.{u} k G) → [IsDiscreteRep A] → R}
variable [IsTopologicalGroup G] [CompactSpace G]
end IsMultiplicativeOn
variable [IsTopologicalGroup G]
end GroundTheory.ProfCoh


