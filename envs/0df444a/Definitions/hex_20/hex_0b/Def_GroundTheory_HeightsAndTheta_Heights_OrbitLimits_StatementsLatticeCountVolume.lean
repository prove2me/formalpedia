-- Prove2me | Definitions.hex_20.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeCountVolume
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeCountVolume
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:19.746234+00:00
-- url     : https://prove2.me/theorems/200b9f2f-8a75-5f88-9108-b5c52894ce99
-- title:
--   Statements Lattice Count Volume
-- statement:
--   Definitions and structural lemmas for Statements Lattice Count Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsLatticeCountVolume.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MeasureTheory
open scoped ENNReal
def LatticeCountVolume.Statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (La : Submodule ℤ E) [DiscreteTopology La]
    [IsZLattice ℝ La] (S T : Set E), MeasurableSet S → (∀ x ∈ S, ∀ y ∈ S, x - y ∈ T) →
      μ S ≤ (({x : E | x ∈ La ∧ x ∈ T}.encard : ℕ∞) : ℝ≥0∞) * ENNReal.ofReal (ZLattice.covolume La μ)
abbrev LatticeCountVolume.stdLattice : Submodule ℤ (Fin 1 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1)))
end GroundTheory.Heights₂.Heights.Targets


