-- Prove2me | Definitions.hex_61.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftCountAlongMultiples
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftCountAlongMultiples
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:46:25.561676+00:00
-- url     : https://prove2.me/theorems/611772b7-0537-5a93-b76e-ded2c3a7d103
-- title:
--   Statements Lift Count Along Multiples
-- statement:
--   Definitions and structural lemmas for Statements Lift Count Along Multiples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsLiftCountAlongMultiples.lean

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
def LiftCountAlongMultiples.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (N : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (P0 : Ideal (MRing ι))
    (II : IntersectionSystem) (a : ℕ) (ι' : Type) [Fintype ι'] (x' : ι' → Ω),
    1 ≤ D → IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) N → IsConjInvariantH N →
    1 ≤ a → (∀ j, x' j ∈ chartLat y (a • N.a) 1) → KH.GeneratesOn y (a • N.a) x' →
    Birational (fun p : Σ _ : Unit, ι' => x' p.2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ((a : ℝ) ^ (D + 1) * II K ι (mCoordIdeal y) (D + 1) (fun _ => N) - ε) *
          ((k : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y N) (chartLat y N.a) (a * k)
end
end GroundTheory.Heights₂.Heights.Targets


