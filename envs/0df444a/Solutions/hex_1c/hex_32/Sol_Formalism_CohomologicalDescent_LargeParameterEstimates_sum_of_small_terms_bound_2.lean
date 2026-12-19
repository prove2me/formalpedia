-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.sum_of_small_terms_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:19:34.113417+00:00
-- url     : https://prove2.me/submissions/c70abdd0-e7f7-4048-baf5-fef0d3059f24

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_12.hex_2d.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_first
import Theorems.hex_46.hex_1d.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_second
import Theorems.hex_fa.hex_18.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_third

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution : SmallSum := by
  intro P X' A T hH hR hB hT
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  obtain ⟨-, -, -, a4, a5⟩ := small_term_bound_first P X' A T hH hR hB hT
  obtain ⟨b1, b2, b3⟩ := small_term_bound_second P X' A hH hR hB
  obtain ⟨-, -, -, c4, c5⟩ := small_term_bound_third P X' A hH hR hB
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left F.m2 hb.le]
end Formalism.CohomologicalDescent.LargeParameterEstimates
