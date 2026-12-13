-- Prove2me | Definitions.hex_fe.hex_7e.Def_ZRS73_19
-- name    : ZRS73_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:59:06.134848+00:00
-- url     : https://prove2.me/theorems/fe7e54a6-c07d-52b0-9cac-cc002143616a
-- title:
--   RSBounds mobius003 port ZRS73_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0939.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_985137152 : largeCheck 985137152 18 29 17921 3070 2251 = true := by decide +kernel

theorem seg_985399296 : largeCheck 985399296 18 29 17924 2251 1733 = true := by decide +kernel

theorem seg_985661440 : largeCheck 985661440 18 29 17926 1733 2022 = true := by decide +kernel
end MoebiusCert.Large


