-- Prove2me | Definitions.hex_69.hex_99.Def_RamanujanLostNotebook_PartI_ch15_ch15Mu
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Mu
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:13:52.451161+00:00
-- url     : https://prove2.me/theorems/6999c049-4d3b-4d92-8285-bebf73fb65cf
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Mu
-- statement:
--   μ(q)=q^{1/5}F(q⁵)/F(q^{1/5}), (15.6.23), p.347; μ>0 for 0<q<1, with positive real fractional powers.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- μ(q)=q^{1/5}F(q⁵)/F(q^{1/5}), (15.6.23), p.347; μ>0 for 0<q<1, with positive real fractional powers. -/
def ch15Mu (q : ℝ) : ℝ :=
  Real.rpow q (1 / 5 : ℝ) * ch15F (q ^ 5) / ch15F (Real.rpow q (1 / 5 : ℝ))

end RamanujanLostNotebook.PartI

end


