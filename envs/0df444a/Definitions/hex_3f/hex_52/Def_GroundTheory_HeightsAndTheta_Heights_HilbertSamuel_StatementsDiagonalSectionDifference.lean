-- Prove2me | Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:16:12.723371+00:00
-- url     : https://prove2.me/theorems/3f5241b2-edc8-5fed-a48f-0559436e82f8
-- title:
--   Statements Diagonal Section Difference
-- statement:
--   Definitions and structural lemmas for Statements Diagonal Section Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsDiagonalSectionDifference.lean

import Mathlib
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
def DiagonalSectionDifference.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ),
    1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) →
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop,
      (Module.finrank ℚ (chartLatQ y ((j : ℤ) • (1 : K → ℤ)) 1) : ℝ) ≤
        (Module.finrank ℚ (chartLatQ y ((j : ℤ) • (1 : K → ℤ) - 1) 1) : ℝ) + C * (j : ℝ) ^ (D - 1)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


