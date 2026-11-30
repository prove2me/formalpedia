-- Prove2me | Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:04:42.475057+00:00
-- url     : https://prove2.me/theorems/45722b47-940c-5294-a2a3-0215bb1dbbb0
-- title:
--   Statements Nm Sections Rank Bound
-- statement:
--   Definitions and structural lemmas for Statements Nm Sections Rank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNmSectionsRankBound.lean

import Mathlib
import Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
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
def NmSectionsRankBound.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (a : K → ℤ),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    (∀ τ : ℕ, Module.Finite ℤ (chartLatNm y a τ)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℕ, (Module.finrank ℤ (chartLatNm y a τ) : ℝ) ≤ C * ((τ : ℝ) + 1) ^ D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


