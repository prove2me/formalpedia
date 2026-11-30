-- Prove2me | Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartFiniteIrrel
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartFiniteIrrel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:45:08.167463+00:00
-- url     : https://prove2.me/theorems/60835361-b6f6-58ec-a124-1ef88aceaf41
-- title:
--   Statements Chart Finite Irrel
-- statement:
--   Definitions and structural lemmas for Statements Chart Finite Irrel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsChartFiniteIrrel.lean

import Mathlib
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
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
def ChartFiniteIrrel.Statement : Prop :=
  ∀ (K : Type u) [Fintype K] (ι : K → Type v) [∀ k, Fintype (ι k)] (F : Type w) [Field F]
    (V : Ideal (MRingOver F ι)) (f : MRingOver F ι) (i : ∀ k, ι k),
    IsMultiHomogIdeal V → IsMultiHomog f (fun _ => 1) →
    (∀ W ∈ (V ⊔ Ideal.span {f}).minimalPrimes, ¬ IsRelevant W) →
    Module.Finite F (MRingOver F ι ⧸ chartIdeal V i)
end GroundTheory.Heights₂.Heights.Targets


