-- Prove2me | Definitions.hex_d7.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StAreaMultiplicity
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StAreaMultiplicity
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:41:07.428713+00:00
-- url     : https://prove2.me/theorems/d76c738a-317f-4a9d-935a-e44867835485
-- title:
--   St Area Multiplicity
-- statement:
--   Definitions and structural lemmas for St Area Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StAreaMultiplicity.lean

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
namespace GroundTheory.Heights₂.Heights
open MeasureTheory Module
open scoped ENNReal
noncomputable section
def areaJacobian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) : ℝ :=
  √(LinearMap.det (LinearMap.adjoint L ∘ₗ L))
def AreaMultiplicity.Statement : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (k : ℕ),
    finrank ℝ E = k → finrank ℝ F = k →
    ∀ (A : Set E) (f : E → F) (f' : E → E →L[ℝ] F), MeasurableSet A →
      (∀ x ∈ A, HasFDerivWithinAt f (f' x) A x) →
      ∫⁻ x in A, ENNReal.ofReal (areaJacobian (f' x : E →ₗ[ℝ] F)) ∂(μH[(k : ℝ)]) =
        ∫⁻ y, (({x ∈ A | f x = y}.encard : ℕ∞) : ℝ≥0∞) ∂(μH[(k : ℝ)])
end
end GroundTheory.Heights₂.Heights


