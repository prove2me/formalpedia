-- Prove2me | solution 1 for Zhang2026SptLpt.cor2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T11:34:11.972141+00:00
-- url     : https://prove2.me/submissions/e4903408-cdc4-425e-8b1c-6867e6338457
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Theorems.hex_8e.hex_dd.Thm_Zhang2026SptLpt_thm3
import Theorems.hex_3e.hex_94.Thm_Zhang2026SptLpt_thm4
import Mathlib

open Zhang2026SptLpt
open Finset Filter Topology

theorem solution (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) :
    LowerCmax s h (LF s h hh hhm) ∧ UpperCmax s h (UT s h (by omega)) :=
  ⟨thm4 m h s hh hhm hs hmono, thm3 m h s hh hhm hs hmono⟩
