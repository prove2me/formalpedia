-- Prove2me | Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
-- name    : RamanujanLostNotebook_PartI_ch02_ch02RReal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:33:01.644119+00:00
-- url     : https://prove2.me/theorems/331ad872-b62f-44fa-bcb1-cec4138c0104
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02RReal
-- statement:
--   Positive-real branch of R(q) on 0<q<1, with q^(1/5) the positive real fifth root. Real projection is used only where the defining series is real.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Positive-real branch of R(q) on 0<q<1, with q^(1/5) the positive real fifth root. Real projection is used only where the defining series is real. -/
noncomputable def ch02RReal (q : ℝ) : ℝ := (ch02R (q : ℂ) ((Real.rpow q (1 / 5 : ℝ) : ℝ) : ℂ)).re

end RamanujanLostNotebook.PartI

end


