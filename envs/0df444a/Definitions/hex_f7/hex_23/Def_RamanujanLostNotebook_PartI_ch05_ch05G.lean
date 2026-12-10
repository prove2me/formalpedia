-- Prove2me | Definitions.hex_f7.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05G
-- name    : RamanujanLostNotebook_PartI_ch05_ch05G
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:55:05.912987+00:00
-- url     : https://prove2.me/theorems/f723d181-4c52-47c1-befb-da5d7a5847e1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05G
-- statement:
--   Restricted relative decompositions Gᵣ(j), (5.2.2)–(5.2.5), p.128, as subsets of {0,…,m−1}. The last inequality j+2≤i+m for every pair of members means max−min≤m−2 without natural subtraction. For m=1 and r>0 there are none.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Restricted relative decompositions Gᵣ(j), (5.2.2)–(5.2.5), p.128, as subsets of {0,…,m−1}. The last inequality j+2≤i+m for every pair of members means max−min≤m−2 without natural subtraction. For m=1 and r>0 there are none. -/
noncomputable def ch05G (m r j : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range m).powerset.filter (fun s =>
    s.card = r ∧ ch05Separated s ∧
    (∀ i ∈ s, ∀ k ∈ s, k + 2 ≤ i + m) ∧ (∑ i ∈ s, i) % m = j)

end RamanujanLostNotebook.PartI

end


