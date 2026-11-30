-- Prove2me | Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreInfinite
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreInfinite
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:35:18.873862+00:00
-- url     : https://prove2.me/theorems/f39386ff-7160-4d40-9001-21ce371d9ea7
-- title:
--   St Holomorphic Fibre Infinite
-- statement:
--   Definitions and structural lemmas for St Holomorphic Fibre Infinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StHolomorphicFibreInfinite.lean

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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
noncomputable section
def HolomorphicFibreInfinite.Statement : Prop :=
  ∀ (k d : ℕ) (U : Set (Fin k → ℂ)) (f : (Fin k → ℂ) → Fin d → ℂ),
    d < k → IsOpen U → U.Nonempty → DifferentiableOn ℂ f U →
      ∃ y : Fin d → ℂ, {t | t ∈ U ∧ f t = y}.Infinite
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


