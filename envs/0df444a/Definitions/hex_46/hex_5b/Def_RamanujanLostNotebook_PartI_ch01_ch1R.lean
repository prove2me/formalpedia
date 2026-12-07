-- Prove2me | Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
-- name    : RamanujanLostNotebook_PartI_ch01_ch1R
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:13:18.142389+00:00
-- url     : https://prove2.me/theorems/465bcb91-9691-4709-9c64-cd6218479916
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 1: ch1R
-- statement:
--   The Rogers–Ramanujan function in the logarithmic coordinate `q = exp t`,
--   with the coherent fifth root `exp(t/5)`. This is the product (1.1.2), p. 9;
--   it is not the Rogers–Ramanujan series G or H. Its equality with the continued
--   fraction is quoted from Rogers and is excluded by the binding scope ruling. The analytic domain is `t.re < 0`.
--   Using a logarithmic coordinate preserves powers at q, q², q³, q⁴ and q⁵.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1.

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The Rogers–Ramanujan function in the logarithmic coordinate `q = exp t`,
with the coherent fifth root `exp(t/5)`. This is the product (1.1.2), p. 9;
it is not the Rogers–Ramanujan series G or H. Its equality with the continued
fraction is quoted from Rogers and is excluded by the binding scope ruling. The analytic domain is `t.re < 0`.
Using a logarithmic coordinate preserves powers at q, q², q³, q⁴ and q⁵. -/
noncomputable def ch1R (t : ℂ) : ℂ :=
  Complex.exp (t / 5) *
    (qPochInf (Complex.exp t) (Complex.exp (5 * t)) *
      qPochInf (Complex.exp (4 * t)) (Complex.exp (5 * t))) /
    (qPochInf (Complex.exp (2 * t)) (Complex.exp (5 * t)) *
      qPochInf (Complex.exp (3 * t)) (Complex.exp (5 * t)))

end RamanujanLostNotebook.PartI

end


