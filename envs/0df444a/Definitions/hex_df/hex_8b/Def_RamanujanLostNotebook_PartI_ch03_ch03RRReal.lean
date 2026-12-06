-- Prove2me | Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
-- name    : RamanujanLostNotebook_PartI_ch03_ch03RRReal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:17:49.076702+00:00
-- url     : https://prove2.me/theorems/df8b92c2-8c8a-43c5-8ca4-b46fb36d577b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03RRReal
-- statement:
--   Positive-real branch of R(q)=q^(1/5)F(q), (3.1.1). Only 0<q<1
--   is used with this function. The real part selects the real value of F at a
--   real base; the underlying complex-sequence convergence is stated separately.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Positive-real branch of R(q)=q^(1/5)F(q), (3.1.1). Only 0<q<1
is used with this function. The real part selects the real value of F at a
real base; the underlying complex-sequence convergence is stated separately. -/
noncomputable def ch03RRReal (q : ℝ) : ℝ :=
  Real.rpow q (1 / 5 : ℝ) * (ch03RRF (q : ℂ)).re

end RamanujanLostNotebook.PartI

end


