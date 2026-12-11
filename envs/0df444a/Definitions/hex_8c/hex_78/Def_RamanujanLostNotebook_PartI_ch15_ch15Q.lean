-- Prove2me | Definitions.hex_8c.hex_78.Def_RamanujanLostNotebook_PartI_ch15_ch15Q
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Q
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:09:43.864228+00:00
-- url     : https://prove2.me/theorems/8c78ef92-6252-466c-adbf-655afd679e62
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Q
-- statement:
--   Q(q)=1+(240)∑_{n≥1}n^3q^n/(1-q^n), the real Eisenstein series (15.2.9), p.329, absolutely convergent for |q|<1. This R is unrelated to the eta quotients named R later in the chapter.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Q(q)=1+(240)∑_{n≥1}n^3q^n/(1-q^n), the real Eisenstein series (15.2.9), p.329, absolutely convergent for |q|<1. This R is unrelated to the eta quotients named R later in the chapter. -/
def ch15Q (q : ℝ) : ℝ :=
  1 + (240 : ℝ) * ∑' n : ℕ,
    ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ (n + 1) / (1 - q ^ (n + 1))

end RamanujanLostNotebook.PartI

end


