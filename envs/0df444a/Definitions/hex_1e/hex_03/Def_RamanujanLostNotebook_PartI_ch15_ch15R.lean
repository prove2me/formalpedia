-- Prove2me | Definitions.hex_1e.hex_03.Def_RamanujanLostNotebook_PartI_ch15_ch15R
-- name    : RamanujanLostNotebook_PartI_ch15_ch15R
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:09:39.3789+00:00
-- url     : https://prove2.me/theorems/1e032ee5-9399-4d7e-8fa2-9980e9d68be7
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15R
-- statement:
--   R(q)=1+(-504)∑_{n≥1}n^5q^n/(1-q^n), the real Eisenstein series (15.2.10), p.329, absolutely convergent for |q|<1. This R is unrelated to the eta quotients named R later in the chapter.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- R(q)=1+(-504)∑_{n≥1}n^5q^n/(1-q^n), the real Eisenstein series (15.2.10), p.329, absolutely convergent for |q|<1. This R is unrelated to the eta quotients named R later in the chapter. -/
def ch15R (q : ℝ) : ℝ :=
  1 + (-504 : ℝ) * ∑' n : ℕ,
    ((n + 1 : ℕ) : ℝ) ^ 5 * q ^ (n + 1) / (1 - q ^ (n + 1))

end RamanujanLostNotebook.PartI

end


