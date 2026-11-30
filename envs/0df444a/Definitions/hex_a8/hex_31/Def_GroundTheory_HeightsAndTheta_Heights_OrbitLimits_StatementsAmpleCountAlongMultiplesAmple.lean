-- Prove2me | Definitions.hex_a8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiplesAmple
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiplesAmple
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:57.839245+00:00
-- url     : https://prove2.me/theorems/a8313ec4-b314-5523-925b-857fef182959
-- title:
--   Statements Ample Count Along Multiples Ample
-- statement:
--   Definitions and structural lemmas for Statements Ample Count Along Multiples Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsAmpleCountAlongMultiplesAmple.lean

import Mathlib
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def AmpleCountAlongMultiples.StatementAmple : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (N : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (P0 : Ideal (MRing ι))
    (II : IntersectionSystem),
    1 ≤ D → IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) N → IsConjInvariantH N →
    KH.AmpleV ℚ (KH.genIdeal y) N.a →
    (∃ c : ℕ, 1 ≤ c ∧ KH.AmpleV ℚ (KH.genIdeal y) (c • N.a - fun _ => 1)) →
    (∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal ℓ y) N.a) →
    ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 1 ≤ b ∧ ∀ᶠ k : ℕ in atTop,
      (II K ι (mCoordIdeal y) (D + 1) (fun _ => N) - ε) *
          (((b * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y N) (chartLat y N.a) (b * k)
end
end GroundTheory.Heights₂.Heights.Targets


