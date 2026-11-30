-- Prove2me | Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:38.365671+00:00
-- url     : https://prove2.me/theorems/1d6ff9f8-a4ee-5537-8e24-d2fa18c858ee
-- title:
--   St Arith NMLift
-- statement:
--   Definitions and structural lemmas for St Arith NMLift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StArithNMLift.lean

import Mathlib
import Definitions.hex_0c.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsArithNakaiMoishezon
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
section Objects
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def IsGenBySmallSections (y : (Σ k, ι k) → Ω) (L : HermLine ι) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (q : ℕ) (w : Fin q → Ω),
    (∀ j, w j ∈ chartLat y (GroundTheory.Heights₂.Heights.Inter.hermZpow L n).a 1) ∧
    KH.GeneratesOn y (GroundTheory.Heights₂.Heights.Inter.hermZpow L n).a w ∧
    ∃ c : ℝ, c < 1 ∧
      ∀ j, IsBoundedH (mCoordIdeal y) y (GroundTheory.Heights₂.Heights.Inter.hermZpow L n) 1 c (w j)
end Objects
def ArithNMLift.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (L : HermLine ι) (P0 : Ideal (MRing ι)),
    IsArithVar (mCoordIdeal y) (D + 1) →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) L → IsConjInvariantH L →
    IsAmpleOnModel y L.a →
    (∃ m : ℕ, 1 ≤ m ∧ ∃ s ∈ chartLat y (GroundTheory.Heights₂.Heights.Inter.hermZpow L m).a 1, s ≠ 0 ∧
      ∃ c : ℝ, c < 1 ∧ IsBoundedH (mCoordIdeal y) y (GroundTheory.Heights₂.Heights.Inter.hermZpow L m) 1 c s) →
    (∀ (W : Ideal (MRing ι)) (e : ℕ), IsArithVar W (e + 1) → mCoordIdeal y ≤ W → e < D →
      ∀ (Ω' : Type) [Field Ω'] (y' : (Σ k, ι k) → Ω'), mCoordIdeal y' = W → IsGenBySmallSections y' L) →
    IsGenBySmallSections y L
end
end GroundTheory.Heights₂.Heights.Targets


