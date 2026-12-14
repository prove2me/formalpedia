-- Prove2me | Definitions.hex_c4.hex_89.Def_RamanujanLostNotebook_PartI_ch06_ch6PeriodicDen
-- name    : RamanujanLostNotebook_PartI_ch06_ch6PeriodicDen
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:50:11.819569+00:00
-- url     : https://prove2.me/theorems/c489e5ec-cf15-41c1-96e7-d3cd6492420f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6PeriodicDen
-- statement:
--   Partial denominators of (6.8.3): n denominators a followed by c, repeated. d₀=0, so the ordinary fraction has leading zero and its value A/B is the displayed reciprocal nesting.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial denominators of (6.8.3): n denominators a followed by c, repeated. d₀=0, so the ordinary fraction has leading zero and its value A/B is the displayed reciprocal nesting. -/
def ch6PeriodicDen (a c : ℝ) (n j : ℕ) : ℂ :=
  if j = 0 then 0 else if j % (n + 1) = 0 then (c : ℂ) else (a : ℂ)

end RamanujanLostNotebook.PartI

end


