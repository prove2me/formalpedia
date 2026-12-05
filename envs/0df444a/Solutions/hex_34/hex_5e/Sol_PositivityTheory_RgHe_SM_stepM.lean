-- Prove2me | solution 1 for PositivityTheory.RgHe.SM.stepM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:56:54.576374+00:00
-- url     : https://prove2.me/submissions/7bdbd09d-f67e-4758-a981-32705ddc8a99

import Definitions.hex_34.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ModelWalkOfInputs
import Definitions.hex_5a.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_StepM
import Theorems.hex_d2.hex_c1.Thm_PositivityTheory_RgHe_SM_model_walk_of_inputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
theorem solution : PositivityTheory.RgHe.Models → PositivityTheory.RgHe.OfInt → PositivityTheory.RgHe.Seed → PositivityTheory.RgHe.DecEx2 → PositivityTheory.RgHe.StepM := by
  exact model_walk_of_inputs
