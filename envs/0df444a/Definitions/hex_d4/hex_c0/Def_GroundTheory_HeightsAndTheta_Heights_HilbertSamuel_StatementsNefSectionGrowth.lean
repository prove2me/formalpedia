-- Prove2me | Definitions.hex_d4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionGrowth
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionGrowth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:42:19.407393+00:00
-- url     : https://prove2.me/theorems/d4c09d28-60dc-5304-bf03-9e450a1d0525
-- title:
--   Statements Nef Section Growth
-- statement:
--   Definitions and structural lemmas for Statements Nef Section Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNefSectionGrowth.lean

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
def NefSectionGrowth.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (a : K → ℤ),
    1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → NefOnGenericDeg (mCoordIdeal y) a →
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |(Module.finrank ℚ (chartLatQ y ((n : ℤ) • a) 1) : ℝ) -
          (genDeg (mCoordIdeal y) D a : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ)| ≤ C * (n : ℝ) ^ (D - 1)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


