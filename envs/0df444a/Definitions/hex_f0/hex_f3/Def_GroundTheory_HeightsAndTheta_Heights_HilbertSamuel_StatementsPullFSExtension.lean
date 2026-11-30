-- Prove2me | Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:20.500684+00:00
-- url     : https://prove2.me/theorems/f0f3e92e-4f65-5f3a-b9ee-49f1e2f52e4b
-- title:
--   Statements Pull FSExtension
-- statement:
--   Definitions and structural lemmas for Statements Pull FSExtension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPullFSExtension.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
def PullFSExtension.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω) (e : Fin (D + 1) → Ix κ),
    IsProjFrame x e →
    ∃ m₀ : ConeMetric ℂ (Ix κ), IsSmoothMetric m₀ ∧ IsConjInvariant m₀ ∧
      IsSemipositiveRel ⊥ (coordIdeal ℤ x) (HermLine.ofCone m₀) ∧ IsPullFS x e m₀
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


