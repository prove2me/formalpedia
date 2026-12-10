-- Prove2me | Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
-- name    : RamanujanLostNotebook_PartI_ch13_ch13Gaussian
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:23:16.301148+00:00
-- url     : https://prove2.me/theorems/88a9119b-5539-43cd-b03e-149cb6be6a44
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13Gaussian
-- statement:
--   Gaussian polynomial [n choose j]_q, using q-Pascal recursion. This is the polynomial
--   interpretation of the coefficients of (13.2.1) and (13.8.1), including q=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Gaussian polynomial [n choose j]_q, using q-Pascal recursion. This is the polynomial
interpretation of the coefficients of (13.2.1) and (13.8.1), including q=0. -/
def ch13Gaussian (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => ch13Gaussian q n j + q ^ (j + 1) * ch13Gaussian q n (j + 1)

end RamanujanLostNotebook.PartI

end


