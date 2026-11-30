-- Prove2me | Definitions.hex_4a.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexFormsOnPoints
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexFormsOnPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:56:23.041205+00:00
-- url     : https://prove2.me/theorems/4ad6b951-13f1-4864-b11c-d5959ddc6994
-- title:
--   Statements Complex Forms On Points
-- statement:
--   Definitions and structural lemmas for Statements Complex Forms On Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsComplexFormsOnPoints.lean

import Mathlib
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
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
def ComplexFormsOnPoints.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)),
    P.IsPrime → IsRelevant P →
    ∀ F : MvPolynomial (Σ k, ι k) ℂ, (∀ z ∈ mcPts P, eval z F = 0) →
      F ∈ P.map (MvPolynomial.map (Int.castRingHom ℂ))
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


