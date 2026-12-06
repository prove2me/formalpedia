-- Prove2me | Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
-- name    : RamanujanLostNotebook_PartI_ch15_ch15U
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:09:41.902573+00:00
-- url     : https://prove2.me/theorems/6de790c6-6627-4a77-aeff-f59daf36631f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15U
-- statement:
--   U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. -/
def ch15U (q : ℝ) : ℝ :=
  Real.rpow q (1 / 5 : ℝ) *
    ((qPochInf (q : ℂ) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5)) /
      (qPochInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) *
        qPochInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5))).re

end RamanujanLostNotebook.PartI

end


