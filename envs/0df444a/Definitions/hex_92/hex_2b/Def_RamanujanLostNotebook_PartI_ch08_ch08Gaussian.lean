-- Prove2me | Definitions.hex_92.hex_2b.Def_RamanujanLostNotebook_PartI_ch08_ch08Gaussian
-- name    : RamanujanLostNotebook_PartI_ch08_ch08Gaussian
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:58:41.10036+00:00
-- url     : https://prove2.me/theorems/922b7879-e5e3-456f-93bc-2a3395c2655c
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 8: ch08Gaussian
-- statement:
--   Gaussian quotient on the chapter domain |q|<1, (8.2.4)--(8.2.5), p.200.
--   The upper index is integral to preserve the negative upper indices in (8.2.6),
--   (8.2.8). It is zero unless 0<=k<=n; in particular negative upper indices give
--   zero, including k=0. For nonnegative n the quotient is the usual Gaussian
--   polynomial on |q|<1. No value on a root of unity is used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Gaussian quotient on the chapter domain |q|<1, (8.2.4)--(8.2.5), p.200.
The upper index is integral to preserve the negative upper indices in (8.2.6),
(8.2.8). It is zero unless 0<=k<=n; in particular negative upper indices give
zero, including k=0. For nonnegative n the quotient is the usual Gaussian
polynomial on |q|<1. No value on a root of unity is used. -/
noncomputable def ch08Gaussian (q : ℂ) (n : ℤ) (k : ℕ) : ℂ :=
  if 0 ≤ n ∧ (k : ℤ) ≤ n then
    qPoch q q n.toNat / (qPoch q q k * qPoch q q (n.toNat - k))
  else 0

end RamanujanLostNotebook.PartI

end


