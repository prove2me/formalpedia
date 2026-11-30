-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_smooth_0e55312203dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:48.352247+00:00
-- url     : https://prove2.me/submissions/4408a820-af31-439c-99d2-2f5739f8c9f3

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
import Theorems.hex_3b.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
namespace GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
theorem _root_.solution (j : Fin 2) : cpAtlas.SmoothOn (cpMid j) (cpEta j) := by
  intro k
  have hsub : (CP.chart k).target ∩ (CP.chart k).symm ⁻¹' cpMid j ⊆ {z | CP.chartVec k z j ≠ 0} :=
    fun z hz => hz.2.1.1
  exact (cpBump.contDiff.comp_contDiffOn ((transition_contDiffOn k j).mono hsub)).sub
    contDiffOn_const
end GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
