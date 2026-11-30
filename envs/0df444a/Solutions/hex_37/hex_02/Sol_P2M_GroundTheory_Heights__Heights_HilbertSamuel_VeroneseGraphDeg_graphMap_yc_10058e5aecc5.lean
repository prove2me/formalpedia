-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGraphDeg_graphMap_yc_10058e5aecc5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:22:38.504524+00:00
-- url     : https://prove2.me/submissions/e5ef15e2-e1dd-471b-ac14-7e38b02ef80e

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_63.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGraphDeg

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGraphDeg
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGraphDeg
theorem _root_.solution {D : ℕ} (i j : Fin (D + 1)) (h : i ≤ j) :
    graphMap (⊥ : Ideal (MRing (GlobalTheory (Fin (D + 1))))) (Veronese.forms D) (X (yc i j h)) =
      C (Ideal.Quotient.mk ⊥ (X ⟨(), i⟩ * X ⟨(), j⟩)) * X () :=
  eval₂Hom_X' _ _ _
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGraphDeg
