-- Prove2me | Definitions.hex_4d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainL2Bound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainL2Bound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:17:58.893611+00:00
-- url     : https://prove2.me/theorems/4da1b9e5-18ea-46c8-bd13-d0371c9a369a
-- title:
--   Fundamental Domain L2 Bound
-- statement:
--   Definitions and structural lemmas for Fundamental Domain L2 Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainL2Bound.lean

import Mathlib
import Definitions.hex_8a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegrableRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace GlobalTheory.QuotLocInt
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] {Γ : Subgroup G} [Countable Γ] {𝓕 : Set G}
end GlobalTheory.QuotLocInt


