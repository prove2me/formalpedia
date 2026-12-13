-- Prove2me | Definitions.hex_f8.hex_77.Def_ZRS71_19
-- name    : ZRS71_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:57:39.179864+00:00
-- url     : https://prove2.me/theorems/f8771d4b-aa12-569f-9d6b-c8ea212938f2
-- title:
--   RSBounds mobius003 port ZRS71_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0913.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_957874176 : largeCheck 957874176 18 29 17672 4927 4889 = true := by decide +kernel

theorem seg_958136320 : largeCheck 958136320 18 29 17674 4889 4636 = true := by decide +kernel

theorem seg_958398464 : largeCheck 958398464 18 29 17677 4636 4085 = true := by decide +kernel
end MoebiusCert.Large


