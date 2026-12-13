-- Prove2me | Definitions.hex_fa.hex_e4.Def_ZRS39_02
-- name    : ZRS39_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:28:30.894624+00:00
-- url     : https://prove2.me/theorems/fae49bb4-04d9-594d-8757-9ca1e8abf385
-- title:
--   RSBounds mobius003 port ZRS39_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0504.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_528744448 : largeCheck 528744448 18 28 13129 6730 6655 = true := by decide +kernel

theorem seg_529006592 : largeCheck 529006592 18 28 13133 6655 6959 = true := by decide +kernel

theorem seg_529268736 : largeCheck 529268736 18 28 13136 6959 6941 = true := by decide +kernel
end MoebiusCert.Large


