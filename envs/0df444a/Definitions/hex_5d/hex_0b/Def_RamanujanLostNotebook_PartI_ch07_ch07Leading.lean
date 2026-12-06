-- Prove2me | Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
-- name    : RamanujanLostNotebook_PartI_ch07_ch07Leading
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:54:11.589491+00:00
-- url     : https://prove2.me/theorems/5d0b5c23-2375-43bf-98eb-060f78ecaeec
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07Leading
-- statement:
--   The positive-root factor of (7.4.1), rationalized to 2/(1+√(1+4a)). For a>0 it equals (√(1+4a)−1)/(2a); at a=0 it gives the removable value 1. Statements disclose this extension.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The positive-root factor of (7.4.1), rationalized to 2/(1+√(1+4a)). For a>0 it equals (√(1+4a)−1)/(2a); at a=0 it gives the removable value 1. Statements disclose this extension. -/
noncomputable def ch07Leading (a : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * a))

end RamanujanLostNotebook.PartI

end


