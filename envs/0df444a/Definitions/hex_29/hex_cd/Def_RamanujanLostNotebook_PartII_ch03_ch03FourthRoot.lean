-- Prove2me | Definitions.hex_29.hex_cd.Def_RamanujanLostNotebook_PartII_ch03_ch03FourthRoot
-- name    : RamanujanLostNotebook_PartII_ch03_ch03FourthRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:29:50.703225+00:00
-- url     : https://prove2.me/theorems/29cd644f-17cc-4050-b48a-bb543ba647d8
-- title:
--   Ramanujan's Lost Notebook Part II, Ch. 3: ch03FourthRoot
-- statement:
--   Coherent fourth root used only in Entry 3.6.3: for nonzero `q`,
--   `exp(Log(q)/4)` with the principal complex logarithm; at zero it is zero.
--   The source's quarter powers are powers of this root, and its half powers
--   are powers of the square of this same root. This fixes a branch without
--   assuming unrelated choices of square and fourth roots.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartII

/-- Coherent fourth root used only in Entry 3.6.3: for nonzero `q`,
`exp(Log(q)/4)` with the principal complex logarithm; at zero it is zero.
The source's quarter powers are powers of this root, and its half powers
are powers of the square of this same root. This fixes a branch without
assuming unrelated choices of square and fourth roots. -/
noncomputable def ch03FourthRoot (q : ℂ) : ℂ := by
  classical
  exact if q = 0 then 0 else Complex.exp (Complex.log q / 4)

end RamanujanLostNotebook.PartII

end


