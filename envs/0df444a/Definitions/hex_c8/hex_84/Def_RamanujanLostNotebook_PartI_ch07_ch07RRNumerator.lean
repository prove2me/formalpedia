-- Prove2me | Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
-- name    : RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:56.337097+00:00
-- url     : https://prove2.me/theorems/c884047c-ebe5-4a2f-a6d6-5d32fac67566
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07RRNumerator
-- statement:
--   Partial numerator a exp(−nx) of R(a,e^{-x}), (7.1.4). For the stated domain a>−1/4, x>0, all finite tails are positive; n starts at 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerator a exp(−nx) of R(a,e^{-x}), (7.1.4). For the stated domain a>−1/4, x>0, all finite tails are positive; n starts at 1. -/
noncomputable def ch07RRNumerator (a x : ℝ) (n : ℕ) : ℂ :=
  ((a * Real.exp (-(n : ℝ) * x) : ℝ) : ℂ)

end RamanujanLostNotebook.PartI

end


