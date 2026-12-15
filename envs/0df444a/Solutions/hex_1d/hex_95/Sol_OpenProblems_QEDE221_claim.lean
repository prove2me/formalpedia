-- Prove2me | solution 1 for OpenProblems.QEDE221.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:54:30.621482+00:00
-- url     : https://prove2.me/submissions/8e454c2b-0223-4dc5-96bc-007343fb073c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_43.hex_29.Def_QED_E221
import Theorems.hex_c2.hex_8a.Thm_OpenProblems_QEDE221_qede221_smooth
import Theorems.hex_79.hex_bf.Thm_OpenProblems_QEDE221_qede221_singular

noncomputable section

theorem solution : OpenProblems.QEDE221.Claim := by
  unfold OpenProblems.QEDE221.Claim
  intro γ hγ
  by_cases hd : Differentiable ℝ γ
  · exact OpenProblems.QEDE221.qede221_smooth γ hγ hd
  · exact OpenProblems.QEDE221.qede221_singular γ hγ hd

end
