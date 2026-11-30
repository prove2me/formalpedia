-- Prove2me | Definitions.hex_9d.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NormSegreSameOrbit
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_NormSegreSameOrbit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T13:33:07.502578+00:00
-- url     : https://prove2.me/theorems/9deb09dd-7222-4f83-8be2-b400801f776d
-- title:
--   Norm Segre Same Orbit
-- statement:
--   Definitions and structural lemmas for Norm Segre Same Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NormSegreSameOrbit.lean

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_91.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsChartRankAdjoin
import Definitions.hex_ba.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOver
import Definitions.hex_33.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherTer
import Definitions.hex_58.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
namespace PullbackDegreeCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
end PullbackDegreeCount


