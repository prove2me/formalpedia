-- Prove2me | Definitions.hex_87.hex_04.Def_RamanujanLostNotebook_PartI_ch05_ch05AltDenom
-- name    : RamanujanLostNotebook_PartI_ch05_ch05AltDenom
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:50:59.902191+00:00
-- url     : https://prove2.me/theorems/87046c38-ee86-4190-ac2c-bb5cf4fe5c00
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05AltDenom
-- statement:
--   Partial denominators a₁,1,a₂,1,… after the initial denominator 1: b₂ⱼ=aⱼ, b₂ⱼ₊₁=1. Source: (5.5.6)–(5.5.7), p.142.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial denominators a₁,1,a₂,1,… after the initial denominator 1: b₂ⱼ=aⱼ, b₂ⱼ₊₁=1. Source: (5.5.6)–(5.5.7), p.142. -/
def ch05AltDenom (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k % 2 = 0 then a (k / 2) else 1

end RamanujanLostNotebook.PartI

end


