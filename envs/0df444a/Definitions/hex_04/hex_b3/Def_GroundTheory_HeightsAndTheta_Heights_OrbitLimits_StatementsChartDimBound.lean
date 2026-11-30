-- Prove2me | Definitions.hex_04.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartDimBound
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartDimBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:18.686443+00:00
-- url     : https://prove2.me/theorems/04b3dc67-3e4d-52cc-9eb7-a5eaf9b7b721
-- title:
--   Statements Chart Dim Bound
-- statement:
--   Definitions and structural lemmas for Statements Chart Dim Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsChartDimBound.lean

import Mathlib
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
def ChartDimBound.Statement : Prop :=
  ∀ (K : Type u) [Fintype K] (ι : K → Type v) [∀ k, Fintype (ι k)] (F : Type w) [Field F]
    (V : Ideal (MRingOver F ι)) (i : ∀ k, ι k), IsMultiProjPrime V → IsChart V i →
    ringKrullDim (MRingOver F ι ⧸ V) ≤
      ringKrullDim (MRingOver F ι ⧸ chartIdeal V i) + (Fintype.card K : WithBot ℕ∞)
end GroundTheory.Heights₂.Heights.Targets


