-- Prove2me | Definitions.hex_b5.hex_85.Def_RamanujanLostNotebook_PartI_ch10_ch10W
-- name    : RamanujanLostNotebook_PartI_ch10_ch10W
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:38:24.936198+00:00
-- url     : https://prove2.me/theorems/b58543f2-8cbd-4719-97cd-29af56e39918
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 10: ch10W
-- statement:
--   The weight W(r,M) in (10.2.10), p.243. Both Gaussian coefficients have
--   upper index 2M; the last difference is [2M;0]-[2M;-1]=1. This finite weight
--   converts the a=1 Bailey-pair partial sum into a weighted sum of alpha terms.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10.

import Mathlib
import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The weight W(r,M) in (10.2.10), p.243. Both Gaussian coefficients have
upper index 2M; the last difference is [2M;0]-[2M;-1]=1. This finite weight
converts the a=1 Bailey-pair partial sum into a weighted sum of alpha terms. -/
noncomputable def ch10W (q : ℂ) (r M : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc r M,
    q ^ ((M + j + 1) * (M - j)) *
      (ch10Gaussian q (2 * M) ((M : ℤ) - (j : ℤ)) -
       ch10Gaussian q (2 * M) ((M : ℤ) - (j : ℤ) - 1))

end RamanujanLostNotebook.PartI

end


