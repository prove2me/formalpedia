-- Prove2me | Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSameOrderBranchesMeet
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSameOrderBranchesMeet
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:07:42.871296+00:00
-- url     : https://prove2.me/theorems/5f33856d-41a2-459e-8953-9b6e46ddd39a
-- title:
--   St Same Order Branches Meet
-- statement:
--   Definitions and structural lemmas for St Same Order Branches Meet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StSameOrderBranchesMeet.lean

import Mathlib
import Definitions.hex_50.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchNormalisation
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
open MvPolynomial ComplexSets Filter Topology
noncomputable section
def SameOrderBranchesMeet.Statement : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (q : Fin n → ℂ) (c c' : VarBranch I 1 q),
    IsRadicalAt I q → ringKrullDim (curveLocalRing I q) = 1 →
    (∀ f : MvPolynomial (Fin n) ℂ, branchOrder c f = branchOrder c' f) →
      ∃ x ∈ c.image ∩ c'.image, x ≠ q
end
end GroundTheory.Heights₂.Heights


