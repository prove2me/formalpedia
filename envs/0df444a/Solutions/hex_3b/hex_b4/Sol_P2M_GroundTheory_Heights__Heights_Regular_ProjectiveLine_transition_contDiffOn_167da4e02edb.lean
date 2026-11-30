-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:29:54.496137+00:00
-- url     : https://prove2.me/submissions/e7830c8e-e334-4f2e-a181-c9503ebc7ef9

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine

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
theorem _root_.solution (k j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => (2 : ℂ)⁻¹ • CP.chartCoord j (CP.chartInv k z))
      {z | CP.chartVec k z j ≠ 0} :=
  ((CP.contDiffOn_transition k j).restrict_scalars ℝ).const_smul _
end GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
