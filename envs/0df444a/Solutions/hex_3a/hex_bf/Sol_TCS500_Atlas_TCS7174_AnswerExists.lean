-- Prove2me | solution 1 for TCS500.Atlas.TCS7174.AnswerExists
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:08:55.514702+00:00
-- url     : https://prove2.me/submissions/b29abbd6-7e52-4706-98ca-2fad6f5cbb7e

import Definitions.hex_65.hex_3f.Def_TCS500_Check_7174
theorem solution : ∃ answer : ℝ, TCS500_Check_7174 answer := by
  unfold TCS500_Check_7174 TCS500.Full.D.intMulRate
  try dsimp only
  apply Exists.intro
  intros
  rw [sub_self, abs_zero]
  norm_num
