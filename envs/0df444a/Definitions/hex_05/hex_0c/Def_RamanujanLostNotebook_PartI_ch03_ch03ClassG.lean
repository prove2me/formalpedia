-- Prove2me | Definitions.hex_05.hex_0c.Def_RamanujanLostNotebook_PartI_ch03_ch03ClassG
-- name    : RamanujanLostNotebook_PartI_ch03_ch03ClassG
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:05:58.318983+00:00
-- url     : https://prove2.me/theorems/050c54c5-a27c-43ae-af2e-2d356dddbd3b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03ClassG
-- statement:
--   Ramanujan–Weber G_n, (3.4.12), p. 102, for a positive rational n.
--   q=exp(-π√n); the shared χ(q)=(-q;q²)_∞ is used verbatim. The real
--   part is real because q is positive. Fractional powers are positive real
--   powers; no claim uses the definition outside n>0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Ramanujan–Weber G_n, (3.4.12), p. 102, for a positive rational n.
q=exp(-π√n); the shared χ(q)=(-q;q²)_∞ is used verbatim. The real
part is real because q is positive. Fractional powers are positive real
powers; no claim uses the definition outside n>0. -/
noncomputable def ch03ClassG (n : ℚ) : ℝ :=
  Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24) *
    (thetaChi ((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)).re

end RamanujanLostNotebook.PartI

end


