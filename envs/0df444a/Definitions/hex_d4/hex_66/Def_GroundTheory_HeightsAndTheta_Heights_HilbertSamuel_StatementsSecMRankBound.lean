-- Prove2me | Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:53:43.995705+00:00
-- url     : https://prove2.me/theorems/d466d373-0307-5ef4-a8a8-67119a7f3f1d
-- title:
--   Statements Sec MRank Bound
-- statement:
--   Definitions and structural lemmas for Statements Sec MRank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSecMRankBound.lean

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def SecMRankBound.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (b : K → ℕ),
    IsArithVar (mCoordIdeal y) (D + 1) → (∀ k, 1 ≤ b k) →
    (∀ m : ℕ, Module.Finite ℤ (secM y (fun k => m * b k))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (Module.finrank ℤ (secM y (fun k => m * b k)) : ℝ) ≤ C * ((m : ℝ) + 1) ^ D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


