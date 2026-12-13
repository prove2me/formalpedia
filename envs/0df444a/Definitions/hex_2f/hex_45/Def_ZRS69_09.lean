-- Prove2me | Definitions.hex_2f.hex_45.Def_ZRS69_09
-- name    : ZRS69_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:54:07.230408+00:00
-- url     : https://prove2.me/theorems/2f45b464-d547-5157-b0a1-ecd746b3374f
-- title:
--   RSBounds mobius003 port ZRS69_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0881.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_924319744 : largeCheck 924319744 18 29 17359 6268 5940 = true := by decide +kernel

theorem seg_924581888 : largeCheck 924581888 18 29 17362 5940 5843 = true := by decide +kernel

theorem seg_924844032 : largeCheck 924844032 18 29 17364 5843 6218 = true := by decide +kernel
end MoebiusCert.Large


