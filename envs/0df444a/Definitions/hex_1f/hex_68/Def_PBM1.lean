-- Prove2me | Definitions.hex_1f.hex_68.Def_PBM1
-- name    : PBM1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T13:30:03.351265+00:00
-- url     : https://prove2.me/theorems/1f6806ce-ae5c-5c32-8f29-c0072543d4a4
-- title:
--   RSBounds mobius003 port PBM1
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS chain base: PBM1
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_69.hex_90.Def_M003A1

theorem pbm1_a (h : TernaryGoldbach.RSBounds.Goals.FiniteRH 1894438.5122) : True := trivial

theorem pbm1_b (h : TernaryGoldbach.RSBounds.Goals.Schoenfeld1976.PsiThetaLog) : True := trivial


