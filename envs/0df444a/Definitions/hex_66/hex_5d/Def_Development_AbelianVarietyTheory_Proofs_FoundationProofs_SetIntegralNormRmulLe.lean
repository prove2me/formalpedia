-- Prove2me | Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:14:07.686251+00:00
-- url     : https://prove2.me/theorems/665d81b2-7311-51cd-8f67-e3b6ec338d77
-- title:
--   Set Integral Norm Rmul Le
-- statement:
--   Definitions and structural lemmas for Set Integral Norm Rmul Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SetIntegralNormRmulLe.lean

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
open MeasureTheory Filter Set GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.AutomorphicL2Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {f : G → ℂ}
variable [SigmaFinite μ]
end GlobalTheory.AutomorphicL2Pointwise


