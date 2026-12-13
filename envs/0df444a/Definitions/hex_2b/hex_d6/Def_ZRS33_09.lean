-- Prove2me | Definitions.hex_2b.hex_d6.Def_ZRS33_09
-- name    : ZRS33_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:24:56.073417+00:00
-- url     : https://prove2.me/theorems/2bd6d56a-c492-568e-909f-010a33a4adda
-- title:
--   RSBounds mobius003 port ZRS33_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0434.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_455606272 : largeCheck 455606272 18 28 12187 (-6275) (-7435) = true := by decide +kernel

theorem seg_455868416 : largeCheck 455868416 18 28 12191 (-7435) (-7358) = true := by decide +kernel

theorem seg_456130560 : largeCheck 456130560 18 28 12194 (-7358) (-7218) = true := by decide +kernel
end MoebiusCert.Large


