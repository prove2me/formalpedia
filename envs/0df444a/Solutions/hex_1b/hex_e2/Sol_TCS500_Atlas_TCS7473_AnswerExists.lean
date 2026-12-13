-- Prove2me | solution 1 for TCS500.Atlas.TCS7473.AnswerExists
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:08:49.599269+00:00
-- url     : https://prove2.me/submissions/3aa78f84-0e96-483b-93c9-3a330bf0fb2c

import Definitions.hex_db.hex_06.Def_TCS500_Check_7473
theorem solution : ∃ answer : ℝ, TCS500_Check_7473 answer := by
  unfold TCS500_Check_7473 Atlas500.GroupC.TCS7473
  try dsimp only
  apply Exists.intro
  intros
  rw [sub_self, abs_zero]
  norm_num
