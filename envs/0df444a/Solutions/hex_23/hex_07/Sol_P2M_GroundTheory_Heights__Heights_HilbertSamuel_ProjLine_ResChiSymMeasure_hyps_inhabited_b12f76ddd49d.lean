-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_ResChiSymMeasure_hyps_inhabited_b12f76ddd49d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:42:46.076137+00:00
-- url     : https://prove2.me/submissions/5e0be481-e6a6-44b5-b464-d4f3a6e6ed7e

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Theorems.hex_d4.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_measurable_resPt_hsmProjLine_97d4421b2850

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
attribute [local instance] projectiveLineMeasurableSpace
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
namespace ResChiSymMeasure
theorem _root_.solution :
    ∃ d : HSMDatum 1 FnField (Fin 2), Measurable (resPt d) :=
  ⟨hsmProjLine, measurable_resPt_hsmProjLine⟩
end ResChiSymMeasure
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
