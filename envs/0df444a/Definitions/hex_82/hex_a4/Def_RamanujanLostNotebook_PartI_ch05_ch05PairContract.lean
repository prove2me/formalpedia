-- Prove2me | Definitions.hex_82.hex_a4.Def_RamanujanLostNotebook_PartI_ch05_ch05PairContract
-- name    : RamanujanLostNotebook_PartI_ch05_ch05PairContract
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:29.405362+00:00
-- url     : https://prove2.me/theorems/82a4577e-56da-40ac-b48c-e3f922affb00
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05PairContract
-- statement:
--   Partial numerators after the leading 1 on the right of (5.5.5), p.142: a₁,a₁a₂,a₂a₃,… . Denominators are 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerators after the leading 1 on the right of (5.5.5), p.142: a₁,a₁a₂,a₂a₃,… . Denominators are 1. -/
def ch05PairContract (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ≤ 1 then a 1 else a (k - 1) * a k

end RamanujanLostNotebook.PartI

end


