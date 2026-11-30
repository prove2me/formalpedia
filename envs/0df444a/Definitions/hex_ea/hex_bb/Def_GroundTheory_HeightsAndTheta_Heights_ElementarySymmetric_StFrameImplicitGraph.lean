-- Prove2me | Definitions.hex_ea.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFrameImplicitGraph
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFrameImplicitGraph
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:45:11.58644+00:00
-- url     : https://prove2.me/theorems/eabbc49d-cf2f-4414-a71e-f443ec844ae0
-- title:
--   St Frame Implicit Graph
-- statement:
--   Definitions and structural lemmas for St Frame Implicit Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StFrameImplicitGraph.lean

import Mathlib
import Definitions.hex_bf.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFrameJacobianGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
noncomputable section
open MvPolynomial
def FrameImplicitGraph.Statement : Prop :=
  ∀ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (I : Finset (Fin n))
    (f : {j // j ∉ I} → MvPolynomial (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)),
    (∀ k, eval (fun i => z i) (f k) = 0) → eval (fun i => z i) (frameJacobianDet b I f) ≠ 0 →
    ∀ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U → z ∈ U →
      ∃ (Ω : Set (I → ℂ)) (V : Set (EuclideanSpace ℂ (Fin n))) (g : (I → ℂ) → EuclideanSpace ℂ (Fin n)),
        IsOpen Ω ∧ IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ DifferentiableOn ℂ g Ω ∧
          (∀ w ∈ Ω, frameProj b I (g w) = w) ∧
          {x : EuclideanSpace ℂ (Fin n) | ∀ k, eval (fun i => x i) (f k) = 0} ∩ V = g '' Ω
end
end GroundTheory.Heights₂.Heights


