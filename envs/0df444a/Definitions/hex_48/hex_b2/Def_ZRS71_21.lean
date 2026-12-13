-- Prove2me | Definitions.hex_48.hex_b2.Def_ZRS71_21
-- name    : ZRS71_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:02.101482+00:00
-- url     : https://prove2.me/theorems/48b27dce-0cf7-510f-b52a-21aaf75c47f1
-- title:
--   RSBounds mobius003 port ZRS71_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0914.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_959184896 : largeCheck 959184896 18 29 17684 4201 3910 = true := by decide +kernel

theorem seg_959447040 : largeCheck 959447040 18 29 17686 3910 4078 = true := by decide +kernel
end MoebiusCert.Large


