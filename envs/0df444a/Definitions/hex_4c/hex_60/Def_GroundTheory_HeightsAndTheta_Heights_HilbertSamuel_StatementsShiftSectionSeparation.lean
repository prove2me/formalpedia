-- Prove2me | Definitions.hex_4c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionSeparation
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionSeparation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:47:33.674132+00:00
-- url     : https://prove2.me/theorems/4c60754a-ecbe-4bb9-af55-583f568b157b
-- title:
--   Statements Shift Section Separation
-- statement:
--   Definitions and structural lemmas for Statements Shift Section Separation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsShiftSectionSeparation.lean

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
def ShiftSectionSeparation.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y → IsSmoothHerm A →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ (n : ℕ) (s : Ω),
      s ∈ chartLat y (HermLine.zcomb A (fsH ι) (q : ℤ) 1).a n → s ≠ 0 →
      ∀ c : ℝ, c < Real.exp (-(C * n * ((q : ℝ) + 1))) →
        ¬ IsBoundedH (mCoordIdeal y) y (HermLine.zcomb A (fsH ι) (q : ℤ) 1) n c s
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


