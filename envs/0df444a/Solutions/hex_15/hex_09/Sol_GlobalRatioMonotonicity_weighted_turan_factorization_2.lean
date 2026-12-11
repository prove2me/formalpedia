-- Prove2me | solution 2 for GlobalRatioMonotonicity.weighted_turan_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:32:34.112516+00:00
-- url     : https://prove2.me/submissions/52572c56-779a-4b5d-8944-43cbcb5fba01

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (m u v c : Rat) :
    deltaExpanded m u v c = deltaFactored m u v c := by
  unfold deltaExpanded deltaFactored
  grind
