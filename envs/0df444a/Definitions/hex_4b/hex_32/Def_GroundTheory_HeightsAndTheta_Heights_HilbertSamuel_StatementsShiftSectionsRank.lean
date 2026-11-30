-- Prove2me | Definitions.hex_4b.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionsRank
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionsRank
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:47:12.856855+00:00
-- url     : https://prove2.me/theorems/4b32bd21-1b29-54fe-a9a9-8524f431be48
-- title:
--   Statements Shift Sections Rank
-- statement:
--   Definitions and structural lemmas for Statements Shift Sections Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsShiftSectionsRank.lean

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
def ShiftSectionsRank.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (P0 : Ideal (MRing ι)),
    IsArithVar (mCoordIdeal y) (D + 1) → P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) A →
    ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun n : ℕ =>
          (Module.finrank ℤ (chartLat y (HermLine.zcomb A (fsH ι) (q : ℤ) 1).a n) : ℝ) /
            ((n : ℝ) ^ D / (D.factorial : ℝ))) atTop
        (𝓝 (genDeg (mCoordIdeal y) D (HermLine.zcomb A (fsH ι) (q : ℤ) 1).a : ℝ))
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


