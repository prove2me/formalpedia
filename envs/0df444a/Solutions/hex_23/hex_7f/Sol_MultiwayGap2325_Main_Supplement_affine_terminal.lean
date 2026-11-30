-- Prove2me | solution 1 for MultiwayGap2325.Main.Supplement.affine_terminal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:02:55.252783+00:00
-- url     : https://prove2.me/submissions/f36969de-8bba-4647-9cf4-d355d1e7bc11

import Definitions.hex_06.hex_ec.Def_MultiwayGap2325_Main_Supplement_AffineData
open MultiwayGap2325.Main.Supplement

theorem solution (q : ℕ) (hq : 2 ≤ q) (T : ℝ)
    (hT0 : 1 / 2 < T) (hT1 : T < 1) :
    TerminalCondition T (affineData q T) := by
  intro S P _ i hi x hx l _
  obtain ⟨_, _, hxi⟩ := hx
  rcases l with _ | j
  · simp [affineData]
  · simp only [affineData, affineWeighting, affineMargin, if_pos hi, hxi, sub_self, zero_div,
      sub_zero, Option.some.injEq]
    by_cases h : i = j
    · subst h; simp [hxi]
    · simp [h, Ne.symm h, hxi]
