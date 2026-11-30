-- Prove2me | Definitions.hex_99.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockSectionsRank
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockSectionsRank
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:40.630729+00:00
-- url     : https://prove2.me/theorems/99052736-813b-58c6-871f-fe5d5a906736
-- title:
--   Statements Block Sections Rank
-- statement:
--   Definitions and structural lemmas for Statements Block Sections Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockSectionsRank.lean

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
noncomputable section
def BlockSectionsRank.Statement : Prop :=
  ∀ (D : ℕ) (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → BlockBirational y k₀ →
    ∃ C : ℝ, ∀ n : ℕ,
      |(Module.finrank ℤ (secM y (blockDeg k₀ n)) : ℝ) -
          (genDeg (mCoordIdeal y) D (unitDeg k₀) : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ)| ≤
        C * ((n : ℝ) + 1) ^ (D - 1)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


