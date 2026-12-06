-- Prove2me | Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
-- name    : RamanujanLostNotebook_PartI_ch13_ch13PLo
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:29.651214+00:00
-- url     : https://prove2.me/theorems/bbc98e8b-2ce1-4e50-bcfe-8175ebaec7e6
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13PLo
-- statement:
--   Lower endpoint of the i-th partial-theta zero interval, i>=1, from 13.9.1.
--   Odd i=2j+1 uses -q^(-4j-2); even i=2j+2 uses -q^(-4j-3).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Lower endpoint of the i-th partial-theta zero interval, i>=1, from 13.9.1.
Odd i=2j+1 uses -q^(-4j-2); even i=2j+2 uses -q^(-4j-3). -/
def ch13PLo (q : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 1 then -(q ^ (2 * i))⁻¹ else -(q ^ (2 * i - 1))⁻¹

end RamanujanLostNotebook.PartI

end


