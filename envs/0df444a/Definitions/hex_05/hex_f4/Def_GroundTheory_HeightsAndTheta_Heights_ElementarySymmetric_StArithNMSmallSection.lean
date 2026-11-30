-- Prove2me | Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:37.578874+00:00
-- url     : https://prove2.me/theorems/05f4b66b-4481-55a9-a719-29d0b4eccf17
-- title:
--   St Arith NMSmall Section
-- statement:
--   Definitions and structural lemmas for St Arith NMSmall Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StArithNMSmallSection.lean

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
def ArithNMSmallSection.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (L : HermLine ι) (P0 : Ideal (MRing ι)) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) L → IsConjInvariantH L →
    IsAmpleOnModel y L.a →
    0 < II K ι (mCoordIdeal y) (D + 1) (fun _ => L) →
    ∃ m : ℕ, 1 ≤ m ∧ ∃ s ∈ chartLat y (GroundTheory.Heights₂.Heights.Inter.hermZpow L m).a 1, s ≠ 0 ∧
      ∃ c : ℝ, c < 1 ∧ IsBoundedH (mCoordIdeal y) y (GroundTheory.Heights₂.Heights.Inter.hermZpow L m) 1 c s
end
end GroundTheory.Heights₂.Heights.Targets


