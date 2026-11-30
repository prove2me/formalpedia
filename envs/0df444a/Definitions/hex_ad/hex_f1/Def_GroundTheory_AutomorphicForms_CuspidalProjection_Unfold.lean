-- Prove2me | Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
-- name    : GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:03.762629+00:00
-- url     : https://prove2.me/theorems/adf1ffab-35e3-4156-a81c-86121becc4a5
-- title:
--   Unfold
-- statement:
--   Definitions and structural lemmas for Unfold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
structure IsProperHom (u : B → G) : Prop where
  continuous : Continuous u
  map_add : ∀ a b, u (a + b) = u a * u b
  isCompact_preimage : ∀ C : Set G, IsCompact C → IsCompact (u ⁻¹' C)
namespace IsProperHom
variable (hu : IsProperHom u)
include hu
end IsProperHom
def avgWeight (ν : Measure B) (u : B → G) (β : G → ℝ) (z : G) : ℝ≥0∞ :=
  ∫⁻ b, ENNReal.ofReal (β (u (-b) * z)) ∂ν
variable {ν : Measure B}
variable {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
end CuspidalProjection
end
end GroundTheory.Automorphic


