-- Prove2me | Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T02:15:39.17893+00:00
-- url     : https://prove2.me/theorems/5293f44d-6641-5177-87d0-6c57abe77b39
-- title:
--   Kernel Locally Finite Continuous
-- statement:
--   Definitions and structural lemmas for Kernel Locally Finite Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology
namespace GlobalTheory.AutomorphicL2KernelContinuous
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Γ : Subgroup G} [DiscreteTopology Γ] {f : G → ℂ}
end GlobalTheory.AutomorphicL2KernelContinuous


