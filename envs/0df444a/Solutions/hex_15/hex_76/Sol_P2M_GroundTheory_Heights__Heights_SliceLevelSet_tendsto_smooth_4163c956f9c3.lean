-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_smooth_4163c956f9c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:57.099475+00:00
-- url     : https://prove2.me/submissions/6d8e52ed-e739-448b-a7f0-682fe2e8a624

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
import Theorems.hex_da.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_tendsto_moll_rOut_7c5b436e7d11

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSet
namespace GroundTheory.Heights₂.Heights.SliceLevelSet
theorem _root_.solution {a : ℝ → ℝ} (ha : Continuous a) (r : ℝ) :
    Tendsto (fun k => smooth a k r) atTop (𝓝 (a r)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous tendsto_moll_rOut ha r
end GroundTheory.Heights₂.Heights.SliceLevelSet
