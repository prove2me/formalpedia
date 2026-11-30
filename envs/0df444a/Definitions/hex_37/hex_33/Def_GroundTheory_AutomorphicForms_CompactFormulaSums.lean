-- Prove2me | Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums
-- name    : GroundTheory_AutomorphicForms_CompactFormulaSums
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:05.343949+00:00
-- url     : https://prove2.me/theorems/3733db4b-46ed-5ee5-b183-44912c57dcda
-- title:
--   Compact Formula Sums
-- statement:
--   Definitions and structural lemmas for Compact Formula Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactFormulaSums.lean

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
end UnitaryRep
namespace RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
end RightCosetSpace
end
end GroundTheory.Automorphic


