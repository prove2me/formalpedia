-- Prove2me | Definitions.hex_46.hex_dc.Def_ZRS69_12
-- name    : ZRS69_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:54:09.643513+00:00
-- url     : https://prove2.me/theorems/46dce0ad-bf09-5562-aaff-9d38f6097f9a
-- title:
--   RSBounds mobius003 port ZRS69_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0883.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_926154752 : largeCheck 926154752 18 29 17377 7627 6979 = true := by decide +kernel

theorem seg_926416896 : largeCheck 926416896 18 29 17379 6979 7024 = true := by decide +kernel

theorem seg_926679040 : largeCheck 926679040 18 29 17382 7024 6492 = true := by decide +kernel
end MoebiusCert.Large


