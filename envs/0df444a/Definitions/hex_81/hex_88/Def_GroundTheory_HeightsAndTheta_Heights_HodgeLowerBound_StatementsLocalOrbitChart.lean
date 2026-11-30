-- Prove2me | Definitions.hex_81.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLocalOrbitChart
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLocalOrbitChart
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:29:10.086535+00:00
-- url     : https://prove2.me/theorems/81880e1a-a698-5979-9347-0264f6a7f095
-- title:
--   Statements Local Orbit Chart
-- statement:
--   Definitions and structural lemmas for Statements Local Orbit Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsLocalOrbitChart.lean

import Mathlib
import Definitions.hex_4b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_Example
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def LocalOrbitChart.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    (y : (Σ k, ι k) → Ω) (n : ℕ), IsArithVar (mCoordIdeal y) (n + 1) → SmoothGenericFibreM y →
    ∀ z₀ ∈ mcPts (mCoordIdeal y), ∃ N : Set ((Σ k, ι k) → ℂ), IsOpen N ∧ z₀ ∈ N ∧
      ∃ κ : ((Σ k, ι k) → ℂ) → (Fin n → ℂ), AnalyticOnNhd ℂ κ N ∧
        (∀ z ∈ N, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → torusSmul c z ∈ N ∧ κ (torusSmul c z) = κ z) ∧
        ∀ z ∈ N ∩ mcPts (mCoordIdeal y), ∀ z' ∈ N ∩ mcPts (mCoordIdeal y), κ z = κ z' →
          ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z' = torusSmul c z
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


