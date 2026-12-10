-- Prove2me | Definitions.hex_8b.hex_e8.Def_RamanujanLostNotebook_PartI_ch02_ch02A1prime
-- name    : RamanujanLostNotebook_PartI_ch02_ch02A1prime
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:33:01.103483+00:00
-- url     : https://prove2.me/theorems/8be8b491-0772-4680-b32d-24c59807194b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02A1prime
-- statement:
--   A1-prime from (2.3.29), p.69: its sixth power is the eta quotient in the S version of Lemma 2.2.3.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- A1-prime from (2.3.29), p.69: its sixth power is the eta quotient in the S version of Lemma 2.2.3. -/
noncomputable def ch02A1prime (n : ℝ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt n / 6) *
    ch02FReal (-Real.exp (-Real.pi * Real.sqrt n)) /
    ch02FReal (-Real.exp (-5 * Real.pi * Real.sqrt n))

end RamanujanLostNotebook.PartI

end


