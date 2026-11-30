-- Prove2me | Definitions.hex_07.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxSmall
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxSmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:47:23.584894+00:00
-- url     : https://prove2.me/theorems/072be405-e022-5f6f-a8c4-d6989e2c9e79
-- title:
--   Statements Curve Box Small
-- statement:
--   Definitions and structural lemmas for Statements Curve Box Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveBoxSmall.lean

import Mathlib
import Definitions.hex_ce.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter
def CurveBoxSmall.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (c : ∀ k, ι k),
    IsArithVar (mCoordIdeal y) 1 → Birational y → (∀ k, y ⟨k, c k⟩ ≠ 0) →
    ∀ (τ : ℕ) (s : Ω), IsSmallH (mCoordIdeal y) y A τ s ↔
      ∀ σ : Ω →+* ℂ, ‖σ (s / chartUnit y c A.a τ)‖ ≤ chartRadius A c (fun p => σ (y p)) ^ τ
namespace CurveBoxSmall
end CurveBoxSmall
end GroundTheory.Heights₂.Heights.Targets


