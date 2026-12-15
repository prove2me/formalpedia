-- Prove2me | solution 1 for LangtonsAnt.aboveChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:56.727326+00:00
-- url     : https://prove2.me/submissions/6e3cbbfc-76e3-4248-b6f2-926472a2ce84

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution {d w : Drift} {r : Strip} {s : Int} (h : aboveChk d w r s = true) :
    ∀ z, inStrip w r z = true → s ≤ d.lvl.lev z := by
  intro z hz
  unfold aboveChk at h
  cases hl : levLower d w r with
  | none => simp [hl] at h
  | some l =>
    simp [hl] at h
    have h1 := levLower_sound hl hz
    show s ≤ d.lev z
    omega
