-- Prove2me | Definitions.hex_8d.hex_37.Def_RamanujanLostNotebook_PartI_ch05_ch05EulerSets
-- name    : RamanujanLostNotebook_PartI_ch05_ch05EulerSets
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:55:01.1106+00:00
-- url     : https://prove2.me/theorems/8d372f96-c1f7-4408-a939-4c8655ab9626
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05EulerSets
-- statement:
--   The nonempty separated index subsets of {1,…,n}. The flag selects Aₙ (containing 1) or Bₙ (not containing 1), p.126. Because the ambient range starts at 1, the latter condition means first index at least 2.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The nonempty separated index subsets of {1,…,n}. The flag selects Aₙ (containing 1) or Bₙ (not containing 1), p.126. Because the ambient range starts at 1, the latter condition means first index at least 2. -/
noncomputable def ch05EulerSets (n : ℕ) (first : Bool) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 n).powerset.filter (fun s =>
    s.Nonempty ∧ ch05Separated s ∧ (if first then 1 ∈ s else 1 ∉ s))

end RamanujanLostNotebook.PartI

end


