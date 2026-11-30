-- Prove2me | solution 1 for Comp.HideOrRunData.hrd_answers_LF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:46:52.89816+00:00
-- url     : https://prove2.me/submissions/c704b44e-fc02-4811-9edc-c82936c85e5b

import Definitions.hex_d9.hex_25.Def_Comp_ModelDataQualitative
import Definitions.hex_3d.hex_f0.Def_Comp_HideOrRunDataQ
import Theorems.hex_1d.hex_d8.Thm_Comp_HideOrRunData_hrd_nonzero
import Theorems.hex_85.hex_c9.Thm_Comp_ModelData_answers_limitReach_of_fix


set_option autoImplicit true
set_option linter.hashCommand false
open Comp
open Comp.HideOrRunData
namespace Comp.HideOrRunData
theorem _root_.solution :
    hrd.toCsgQ.Answers hrd_wf (Objective.limitReach hrdTarget) (Answer.region hrdWinning) :=
  hrd.answers_limitReach_of_fix hrd_shape hrd_stochastic hrd_nonzero hrdTarget hrdWinning
    (by decide)
end Comp.HideOrRunData
