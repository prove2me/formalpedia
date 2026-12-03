-- Prove2me | Definitions.hex_c0.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallApprox
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallApprox
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:10:57.769354+00:00
-- url     : https://prove2.me/theorems/c0e26cbd-2b58-5d91-8e5d-7ac4c8afbdf0
-- title:
--   Statements Nef Small Approx
-- statement:
--   Definitions and structural lemmas for Statements Nef Small Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsNefSmallApprox.lean

import Mathlib
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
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
def NefSmallApprox.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (P0 : Ideal (MRing ι)) (II : IntersectionSystem),
    1 ≤ D → IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) A → IsConjInvariantH A →
    NefOnFibres (mCoordIdeal y) A.a → NefOnGeneric (mCoordIdeal y) A →
    HeightsNonneg II (mCoordIdeal y) A →
    ∀ δ : ℝ, 0 < δ → ∃ (q : ℕ) (B : HermLine ι) (P1 : Ideal (MRing ι)), 1 ≤ q ∧
      IsSmallGeneratedDatum P1 y D B ∧ IsConjInvariantH B ∧
      II K ι (mCoordIdeal y) (D + 1) (fun _ => B) ≤
        (q : ℝ) ^ (D + 1) * (II K ι (mCoordIdeal y) (D + 1) (fun _ => A) + δ) ∧
      ∀ᶠ n : ℕ in atTop, ∃ t : Ω, t ≠ 0 ∧ ∀ s ∈ chartLat y A.a n, IsSmallH (mCoordIdeal y) y A n s →
        s * t ∈ chartLat y B.a (n / q + 1) ∧ IsSmallH (mCoordIdeal y) y B (n / q + 1) (s * t)
end
end GroundTheory.Heights₂.Heights.Targets


