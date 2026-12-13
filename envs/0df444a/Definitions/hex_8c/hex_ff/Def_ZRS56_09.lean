-- Prove2me | Definitions.hex_8c.hex_ff.Def_ZRS56_09
-- name    : ZRS56_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:42:20.661184+00:00
-- url     : https://prove2.me/theorems/8cffe32a-8546-54f0-bdc4-f6ef44a7d57b
-- title:
--   RSBounds mobius003 port ZRS56_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0718.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_753401856 : largeCheck 753401856 18 29 15672 3469 3751 = true := by decide +kernel

theorem seg_753664000 : largeCheck 753664000 18 29 15675 3751 4484 = true := by decide +kernel

theorem seg_753926144 : largeCheck 753926144 18 29 15678 4484 4505 = true := by decide +kernel
end MoebiusCert.Large


