-- Prove2me | solution 1 for LogRankCore.two_pow_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:10:45.535946+00:00
-- url     : https://prove2.me/submissions/4cdfe8bf-602e-4d53-8747-0a9af655e1f9

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ

open LogRankCore

theorem solution {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 1
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih hab
      rw [Nat.pow_succ]
      omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _
