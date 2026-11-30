-- Prove2me | Definitions.hex_ea.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:25:06.549389+00:00
-- url     : https://prove2.me/theorems/ea199c7d-9273-43c3-8c82-fb4b873d62a8
-- title:
--   St Sheet Image Area
-- statement:
--   Definitions and structural lemmas for St Sheet Image Area, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSheetImageArea.lean

import Mathlib
import Definitions.hex_ee.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetComass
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
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
def SheetImageArea.Statement : Prop :=
  ∀ (n d : ℕ) (A : Matrix (Fin d) (Fin n) ℂ) (U : Set (Fin d → ℂ)) (s : (Fin d → ℂ) → Fin n → ℂ),
    IsOpen U → DifferentiableOn ℂ s U → (∀ y ∈ U, A *ᵥ s y = y) →
    ∀ B : Set (EuclideanSpace ℂ (Fin d)), MeasurableSet B → (∀ y ∈ B, WithLp.ofLp y ∈ U) →
    ∀ g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞, Measurable g →
      ∫⁻ y in B, g (WithLp.toLp 2 (s (WithLp.ofLp y))) * ENNReal.ofReal (sheetJac s (WithLp.ofLp y))
          ∂(μH[((2 * d : ℕ) : ℝ)]) =
        ∫⁻ z in (fun y => WithLp.toLp 2 (s (WithLp.ofLp y))) '' B, g z ∂(μH[((2 * d : ℕ) : ℝ)])
end
end GroundTheory.Heights₂.Heights


