-- Prove2me | Definitions.hex_2a.hex_a6.Def_RamanujanLostNotebook_PartI_ch06_ch6Mu
-- name    : RamanujanLostNotebook_PartI_ch06_ch6Mu
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:51:42.80298+00:00
-- url     : https://prove2.me/theorems/2aa68055-c3cb-42ab-bbfc-49443c7b91ad
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6Mu
-- statement:
--   The elementary μ_n of (6.8.1), p.172: reciprocal of the generalized Fibonacci value. Statements use a>0 and n≥1, where the denominator is nonzero; the unused n=0 value is totalized.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The elementary μ_n of (6.8.1), p.172: reciprocal of the generalized Fibonacci value. Statements use a>0 and n≥1, where the denominator is nonzero; the unused n=0 value is totalized. -/
noncomputable def ch6Mu (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (a ^ 2 + 4) /
    (((a + Real.sqrt (a ^ 2 + 4)) / 2) ^ n -
      ((a - Real.sqrt (a ^ 2 + 4)) / 2) ^ n)

end RamanujanLostNotebook.PartI

end


