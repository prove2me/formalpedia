-- Prove2me | Definitions.hex_da.hex_da.Def_RamanujanLostNotebook_PartI_ch05_ch05PairNumer
-- name    : RamanujanLostNotebook_PartI_ch05_ch05PairNumer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:22.244401+00:00
-- url     : https://prove2.me/theorems/dada57f8-ee8e-4238-a559-6ea0fed865cd
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05PairNumer
-- statement:
--   Partial numerators on the left of (5.5.5), p.142: 1,−a₁,a₁,−a₂,a₂,… . Used also for (5.5.1) with aⱼ=a q^(2j−1). Indices start at 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerators on the left of (5.5.5), p.142: 1,−a₁,a₁,−a₂,a₂,… . Used also for (5.5.1) with aⱼ=a q^(2j−1). Indices start at 1. -/
def ch05PairNumer (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ≤ 1 then 1 else if k % 2 = 0 then -a (k / 2) else a (k / 2)

end RamanujanLostNotebook.PartI

end


