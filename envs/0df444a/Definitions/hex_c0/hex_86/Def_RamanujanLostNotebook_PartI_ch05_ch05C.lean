-- Prove2me | Definitions.hex_c0.hex_86.Def_RamanujanLostNotebook_PartI_ch05_ch05C
-- name    : RamanujanLostNotebook_PartI_ch05_ch05C
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:55:03.592956+00:00
-- url     : https://prove2.me/theorems/c0861bb1-0cc2-4157-93fe-a138c695f6e5
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05C
-- statement:
--   Cₘ(r)=Aₘ₋₁(r)∪Bₘ(r), pp.127–128. Subsets lie in {1,…,m}, have r indices and gaps ≥2, and cannot contain both endpoints. All uses have 1≤r≤m/2.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Cₘ(r)=Aₘ₋₁(r)∪Bₘ(r), pp.127–128. Subsets lie in {1,…,m}, have r indices and gaps ≥2, and cannot contain both endpoints. All uses have 1≤r≤m/2. -/
noncomputable def ch05C (m r : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 m).powerset.filter (fun s =>
    s.card = r ∧ ch05Separated s ∧ (1 ∉ s ∨ m ∉ s))

end RamanujanLostNotebook.PartI

end


