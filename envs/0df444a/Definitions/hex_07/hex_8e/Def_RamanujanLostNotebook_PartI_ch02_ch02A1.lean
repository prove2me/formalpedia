-- Prove2me | Definitions.hex_07.hex_8e.Def_RamanujanLostNotebook_PartI_ch02_ch02A1
-- name    : RamanujanLostNotebook_PartI_ch02_ch02A1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:33:06.239172+00:00
-- url     : https://prove2.me/theorems/078ea27a-51aa-4ef0-b89a-0290ddcef678
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02A1
-- statement:
--   Eta quotient A1 in (2.3.8), p.67. The sign in ch02FReal(-exp(...)) implements the printed f(positive q).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Eta quotient A1 in (2.3.8), p.67. The sign in ch02FReal(-exp(...)) implements the printed f(positive q). -/
noncomputable def ch02A1 (n : ℝ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt n / 5) *
    ch02FReal (-Real.exp (-Real.pi * Real.sqrt n / 5)) /
    ch02FReal (-Real.exp (-5 * Real.pi * Real.sqrt n))

end RamanujanLostNotebook.PartI

end


