-- Prove2me | Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
-- name    : GroundTheory_LocalFields_ArtinConductorBrauer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:59:41.486132+00:00
-- url     : https://prove2.me/theorems/8623e1de-9ff4-5281-bf7f-b9d4097c1721
-- title:
--   Artin Conductor Brauer
-- statement:
--   Definitions and structural lemmas for Artin Conductor Brauer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
section Dual
variable {G : Type*} [Group G]
end Dual
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
section Linear
end Linear
variable [IsGalois K L]
section Conditional
variable {E : Subgroup (L ≃ₐ[K] L) → Prop}
end Conditional
section Final
end Final
end GroundTheory.LocalField


