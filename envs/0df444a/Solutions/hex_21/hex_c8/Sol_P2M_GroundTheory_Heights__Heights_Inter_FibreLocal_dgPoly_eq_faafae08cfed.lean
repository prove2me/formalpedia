-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_dgPoly_eq_faafae08cfed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:21.95382+00:00
-- url     : https://prove2.me/submissions/eeba20f1-5fc4-40bb-b8e7-cf59aa7ea6d6

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Theorems.hex_ca.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_gPoly_eq_86cd1b6e61af

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal
namespace GroundTheory.Heights₂.Heights.Inter.FibreLocal
attribute [local instance] _root_.GroundTheory.Heights₂.Heights.Inter.FibreLocal.isProbabilityMeasure_sphere
theorem _root_.solution (k : ℕ) : dgPoly k = FlagBundles.gMixed k := by
  rw [dgPoly, FlagBundles.gMixed, gPoly_eq]
end GroundTheory.Heights₂.Heights.Inter.FibreLocal
