-- Prove2me | Definitions.hex_42.hex_9d.Def_RamanujanLostNotebook_PartI_ch06_ch6PeriodicNum
-- name    : RamanujanLostNotebook_PartI_ch06_ch6PeriodicNum
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:58.645693+00:00
-- url     : https://prove2.me/theorems/429da912-91b2-4f37-a8de-c23d858d5486
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6PeriodicNum
-- statement:
--   Partial numerators of (6.8.3): n numerators 1 followed by b, repeated with period n+1. Index zero is unused.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerators of (6.8.3): n numerators 1 followed by b, repeated with period n+1. Index zero is unused. -/
def ch6PeriodicNum (b : ℝ) (n j : ℕ) : ℂ :=
  if j % (n + 1) = 0 then (b : ℂ) else 1

end RamanujanLostNotebook.PartI

end


