-- Prove2me | Definitions.hex_90.hex_3f.Def_RamanujanLostNotebook_PartI_ch10_ch10U
-- name    : RamanujanLostNotebook_PartI_ch10_ch10U
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:38:09.438187+00:00
-- url     : https://prove2.me/theorems/903fdf4a-0fce-4fef-aea0-673b3b00d2b7
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 10: ch10U
-- statement:
--   The weight U(r,M) in (10.2.12), p.243. Its upper Gaussian index is
--   2M+1 and its exponent is (M+j+2)(M-j), giving the a=q version of the finite
--   Bailey transformation. The empty sum when r>M is zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10.

import Mathlib
import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The weight U(r,M) in (10.2.12), p.243. Its upper Gaussian index is
2M+1 and its exponent is (M+j+2)(M-j), giving the a=q version of the finite
Bailey transformation. The empty sum when r>M is zero. -/
noncomputable def ch10U (q : ℂ) (r M : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc r M,
    q ^ ((M + j + 2) * (M - j)) *
      (ch10Gaussian q (2 * M + 1) ((M : ℤ) - (j : ℤ)) -
       ch10Gaussian q (2 * M + 1) ((M : ℤ) - (j : ℤ) - 1))

end RamanujanLostNotebook.PartI

end


