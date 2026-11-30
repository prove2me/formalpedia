-- Prove2me | Definitions.hex_0a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsFurther
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:51.362618+00:00
-- url     : https://prove2.me/theorems/0a6b5c4a-34cf-5d7e-b074-bf36a393aaf5
-- title:
--   Imports Further
-- statement:
--   Definitions and structural lemmas for Imports Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ImportsFurther.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def ArithmeticVolumeBigDimensionOne.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : HermLine ι) (P0 : Ideal (MRing ι)) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) 1 → Birational y →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) A → NefOnFibres (mCoordIdeal y) A.a →
    IsConjInvariantH A →
    II K ι (mCoordIdeal y) 1 (fun _ => A) ≤ arVolP (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) 1 0
namespace ArithmeticVolumeBigDimensionOne
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
end ArithmeticVolumeBigDimensionOne
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


