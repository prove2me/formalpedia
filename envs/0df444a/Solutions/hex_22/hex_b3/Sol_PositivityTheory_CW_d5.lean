-- Prove2me | solution 1 for PositivityTheory.CW.d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:09:59.869722+00:00
-- url     : https://prove2.me/submissions/7b2d2d59-f7be-4d2c-be24-fe90d80eedc7

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_5a.hex_3a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_D5
import Theorems.hex_71.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_eq_mul_exp_neg_polar_L_mul_exp_polar_L
import Theorems.hex_02.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_L_inP
import Theorems.hex_35.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_k_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.CW
namespace PositivityTheory.CW
theorem _root_.solution : D5 := by
  intro n ε g hg
  have hu : ReciprocityTheory.ChartRestriction.DS.inUJ ε g := hg
  refine ⟨g * NormedSpace.exp (-ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_L g),
    ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_k_mem hu,
    ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_L g,
    (ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_L_inP hu).1,
    ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.eq_mul_exp_neg_polar_L_mul_exp_polar_L⟩
end PositivityTheory.CW
