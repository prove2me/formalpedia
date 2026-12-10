-- Prove2me | Definitions.hex_15.hex_3d.Def_RamanujanLostNotebook_PartI_ch02_ch02A
-- name    : RamanujanLostNotebook_PartI_ch02_ch02A
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:33:09.696441+00:00
-- url     : https://prove2.me/theorems/153d593c-6421-4403-8689-233a80d1bd96
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02A
-- statement:
--   Positive eta quotient A in (2.3.7), p.67, used at positive rational n. The denominator is a positive product on that domain.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Positive eta quotient A in (2.3.7), p.67, used at positive rational n. The denominator is a positive product on that domain. -/
noncomputable def ch02A (n : ℝ) : ℝ :=
  Real.exp (2 * Real.pi * Real.sqrt n / 5) *
    ch02FReal (Real.exp (-2 * Real.pi * Real.sqrt n / 5)) /
    ch02FReal (Real.exp (-10 * Real.pi * Real.sqrt n))

end RamanujanLostNotebook.PartI

end


