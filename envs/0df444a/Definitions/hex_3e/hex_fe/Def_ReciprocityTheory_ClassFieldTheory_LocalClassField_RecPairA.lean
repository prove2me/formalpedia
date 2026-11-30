-- Prove2me | Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:55:52.836162+00:00
-- url     : https://prove2.me/theorems/3efefc5b-8b53-56ca-9ae0-8ae812266728
-- title:
--   Rec Pair A
-- statement:
--   Definitions and structural lemmas for Rec Pair A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPairA.lean

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : TRep ℤ G)
end General
end ReciprocityTheory.DiscreteGroups.LocalClassField


