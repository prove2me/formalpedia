-- Prove2me | Definitions.hex_cc.hex_62.Def_RamanujanLostNotebook_PartI_ch03_ch03Classg__cc6226
-- name    : RamanujanLostNotebook_PartI_ch03_ch03Classg
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:06:01.749373+00:00
-- url     : https://prove2.me/theorems/cc62268d-c028-4722-8c24-cb77ade39940
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03Classg
-- statement:
--   Ramanujan–Weber g_n, (3.4.12), p. 102, for positive rational n.
--   This uses χ(-q)=(q;q²)_∞, unlike G_n's χ(q). Its value is positive
--   for n>0 but g_n⁴-g_n⁻⁴ need not be positive.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Ramanujan–Weber g_n, (3.4.12), p. 102, for positive rational n.
This uses χ(-q)=(q;q²)_∞, unlike G_n's χ(q). Its value is positive
for n>0 but g_n⁴-g_n⁻⁴ need not be positive. -/
noncomputable def ch03Classg (n : ℚ) : ℝ :=
  Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24) *
    (thetaChi (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ))).re

end RamanujanLostNotebook.PartI

end


