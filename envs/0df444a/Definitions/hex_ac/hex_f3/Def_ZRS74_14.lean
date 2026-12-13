-- Prove2me | Definitions.hex_ac.hex_f3.Def_ZRS74_14
-- name    : ZRS74_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T02:00:06.27041+00:00
-- url     : https://prove2.me/theorems/acf3a385-3028-5b8c-b769-42f7df85bfe5
-- title:
--   RSBounds mobius003 port ZRS74_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0949.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_995622912 : largeCheck 995622912 18 29 18017 1879 908 = true := by decide +kernel

theorem seg_995885056 : largeCheck 995885056 18 29 18019 908 (-16) = true := by decide +kernel

theorem seg_996147200 : largeCheck 996147200 18 29 18021 (-16) 81 = true := by decide +kernel
end MoebiusCert.Large


