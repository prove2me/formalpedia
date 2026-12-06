-- Prove2me | Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF
-- name    : RamanujanLostNotebook_PartI_ch08_ch08CF
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:57:39.339537+00:00
-- url     : https://prove2.me/theorems/55b72ea7-50eb-4109-9757-5072d88dedc6
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 8: ch08CF
-- statement:
--   Numerator/denominator continuants for b0+K_(k>=1)(a_k/b_k),
--   used for (8.4.2)--(8.4.3), p.213. Depth zero has pair (b0,1);
--   depth one has pair (b1*b0+a1,b1). Subsequent pairs obey the standard
--   continuant recurrence. Intermediate zero tail denominators do not alter
--   the pair; only its final nonzero denominator permits an ordinary quotient.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Numerator/denominator continuants for b0+K_(k>=1)(a_k/b_k),
used for (8.4.2)--(8.4.3), p.213. Depth zero has pair (b0,1);
depth one has pair (b1*b0+a1,b1). Subsequent pairs obey the standard
continuant recurrence. Intermediate zero tail denominators do not alter
the pair; only its final nonzero denominator permits an ordinary quotient. -/
noncomputable def ch08CF (a b : ℕ → ℂ) (b0 : ℂ) : ℕ → ℂ × ℂ
  | 0 => (b0, 1)
  | 1 => (b 1 * b0 + a 1, b 1)
  | n + 2 =>
    let u := ch08CF a b b0 (n + 1)
    let v := ch08CF a b b0 n
    (b (n + 2) * u.1 + a (n + 2) * v.1,
     b (n + 2) * u.2 + a (n + 2) * v.2)

end RamanujanLostNotebook.PartI

end


