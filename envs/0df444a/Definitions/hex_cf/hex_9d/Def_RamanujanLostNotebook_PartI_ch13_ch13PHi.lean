-- Prove2me | Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
-- name    : RamanujanLostNotebook_PartI_ch13_ch13PHi
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:32.700974+00:00
-- url     : https://prove2.me/theorems/cf9de55f-e8c8-4a77-ac24-1b09282132d3
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13PHi
-- statement:
--   Upper endpoint of the i-th interval: -q^(-4j-1) for i=2j+1 and
--   -q^(-4j-2) for i=2j+2. All subtraction is used only for i>=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Upper endpoint of the i-th interval: -q^(-4j-1) for i=2j+1 and
-q^(-4j-2) for i=2j+2. All subtraction is used only for i>=1. -/
def ch13PHi (q : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 1 then -(q ^ (2 * i - 1))⁻¹ else -(q ^ (2 * i - 2))⁻¹

end RamanujanLostNotebook.PartI

end


