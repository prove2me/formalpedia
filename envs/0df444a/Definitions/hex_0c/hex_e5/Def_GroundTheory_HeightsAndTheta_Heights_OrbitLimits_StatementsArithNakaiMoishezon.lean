-- Prove2me | Definitions.hex_0c.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsArithNakaiMoishezon
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsArithNakaiMoishezon
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:39:36.395509+00:00
-- url     : https://prove2.me/theorems/0ce556fb-2943-5f29-bf4e-438de072b613
-- title:
--   Statements Arith Nakai Moishezon
-- statement:
--   Definitions and structural lemmas for Statements Arith Nakai Moishezon, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsArithNakaiMoishezon.lean

import Mathlib
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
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
def IsAmpleOnModel (y : (Σ k, ι k) → Ω) (a : K → ℤ) : Prop :=
  ∀ e : K → ℤ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (q : ℕ) (w : Fin q → Ω),
    (∀ j, w j ∈ chartLat y (e + (n : ℤ) • a) 1) ∧ KH.GeneratesOn y (e + (n : ℤ) • a) w
end Objects
def ArithNakaiMoishezon.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (L : HermLine ι) (P0 : Ideal (MRing ι)) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) L → IsConjInvariantH L →
    IsAmpleOnModel y L.a →
    (∀ (W : Ideal (MRing ι)) (e : ℕ), IsArithVar W (e + 1) → mCoordIdeal y ≤ W →
      0 < II K ι W (e + 1) (fun _ => L)) →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (q : ℕ) (w : Fin q → Ω),
      (∀ j, w j ∈ chartLat y (GroundTheory.Heights₂.Heights.Inter.hermZpow L n).a 1) ∧
      KH.GeneratesOn y (GroundTheory.Heights₂.Heights.Inter.hermZpow L n).a w ∧
      ∃ c : ℝ, c < 1 ∧
        ∀ j, IsBoundedH (mCoordIdeal y) y (GroundTheory.Heights₂.Heights.Inter.hermZpow L n) 1 c (w j)
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.Targets


