-- Prove2me | Definitions.hex_6d.hex_9f.Def_RamanujanLostNotebook_PartI_ch05_ch05CubeNumer
-- name    : RamanujanLostNotebook_PartI_ch05_ch05CubeNumer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:07.401785+00:00
-- url     : https://prove2.me/theorems/6d9feb1c-0eaa-4625-bbc0-e0d9a7a902b8
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05CubeNumer
-- statement:
--   Partial numerators of the left side of (5.5.7): 1,−ω,−ω²,−ω,−ω²,… . Source p.142; the theorem needs ω primitive, not ω=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerators of the left side of (5.5.7): 1,−ω,−ω²,−ω,−ω²,… . Source p.142; the theorem needs ω primitive, not ω=1. -/
def ch05CubeNumer (omega : ℂ) (k : ℕ) : ℂ :=
  if k ≤ 1 then 1 else if k % 2 = 0 then -omega else -omega ^ 2

end RamanujanLostNotebook.PartI

end


