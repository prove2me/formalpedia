-- Prove2me | Definitions.hex_05.hex_96.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxF
-- name    : RamanujanLostNotebook_PartI_ch06_ch6ApproxF
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:50:12.111062+00:00
-- url     : https://prove2.me/theorems/0596e0c9-7be2-451d-bc83-02fb08b197c1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6ApproxF
-- statement:
--   Algebraic approximation f(a) of (6.6.8), p.167. The real nonnegative square root is intended for a>0; the denominator is then strictly positive.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Algebraic approximation f(a) of (6.6.8), p.167. The real nonnegative square root is intended for a>0; the denominator is then strictly positive. -/
noncomputable def ch6ApproxF (a : ℝ) : ℝ :=
  2 / (a - 1 + Real.sqrt ((a + 1) * (a + 5)))

end RamanujanLostNotebook.PartI

end


