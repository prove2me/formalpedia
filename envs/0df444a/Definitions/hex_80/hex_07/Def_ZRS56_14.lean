-- Prove2me | Definitions.hex_80.hex_07.Def_ZRS56_14
-- name    : ZRS56_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:42:25.097332+00:00
-- url     : https://prove2.me/theorems/80073077-2ef2-563f-a2c8-c4700d7c447f
-- title:
--   RSBounds mobius003 port ZRS56_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0721.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_756547584 : largeCheck 756547584 18 29 15705 3044 3364 = true := by decide +kernel

theorem seg_756809728 : largeCheck 756809728 18 29 15708 3364 2742 = true := by decide +kernel

theorem seg_757071872 : largeCheck 757071872 18 29 15711 2742 2337 = true := by decide +kernel
end MoebiusCert.Large


