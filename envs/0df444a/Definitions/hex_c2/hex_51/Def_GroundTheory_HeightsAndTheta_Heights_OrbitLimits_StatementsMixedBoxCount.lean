-- Prove2me | Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:27:27.42535+00:00
-- url     : https://prove2.me/theorems/c2516ae0-116b-59bd-a1ef-6958c6ed7b12
-- title:
--   Statements Mixed Box Count
-- statement:
--   Definitions and structural lemmas for Statements Mixed Box Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsMixedBoxCount.lean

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
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical in

def MixedBoxCount.Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (La : Submodule ℤ (mixedSpace F)) [DiscreteTopology La]
    [IsZLattice ℝ (E := mixedSpace F) La] (f : InfinitePlace F → ℝ), (∀ w, 0 < f w) →
      {y : mixedSpace F | y ∈ La ∧ ∀ w, normAtPlace w y ≤ f w}.Finite ∧
        Real.log (convexBodyLTFactor F : ℝ) + ∑ w, (mult w : ℝ) * Real.log (f w) -
            Module.finrank ℚ F * Real.log 2 - Real.log (ZLattice.covolume La) ≤
          Real.log ({y : mixedSpace F | y ∈ La ∧ ∀ w, normAtPlace w y ≤ f w}.ncard : ℝ)
end GroundTheory.Heights₂.Heights.Targets


