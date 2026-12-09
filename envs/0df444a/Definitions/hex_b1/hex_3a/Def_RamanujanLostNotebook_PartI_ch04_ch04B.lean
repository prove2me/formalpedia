-- Prove2me | Definitions.hex_b1.hex_3a.Def_RamanujanLostNotebook_PartI_ch04_ch04B
-- name    : RamanujanLostNotebook_PartI_ch04_ch04B
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:55:52.310688+00:00
-- url     : https://prove2.me/theorems/b13a357d-8ea8-4c53-b0ec-cb08e59a9ae1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04B
-- statement:
--   The partition count B_{k,a}(n) from Theorem 4.2.1, printed p.110, as an integer.
--   For nonnegative n a partition is encoded uniquely by multiplicities of parts 0,…,n.
--   Multiplicity of 0 is zero; the weighted sum is n; each pair of adjacent multiplicities
--   has sum<k; the number of ones is<a. For k≥2 these are equivalent to the source's
--   difference-at-distance k−1 and at-most a−1 ones conditions.
--   Negative arguments give 0, essential for the shifted formulas; B_{k,a}(0)=1 for k,a>0.
--   All counts are finite. The upper bound n on each multiplicity follows from the weight n.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The partition count B_{k,a}(n) from Theorem 4.2.1, printed p.110, as an integer.
For nonnegative n a partition is encoded uniquely by multiplicities of parts 0,…,n.
Multiplicity of 0 is zero; the weighted sum is n; each pair of adjacent multiplicities
has sum<k; the number of ones is<a. For k≥2 these are equivalent to the source's
difference-at-distance k−1 and at-most a−1 ones conditions.
Negative arguments give 0, essential for the shifted formulas; B_{k,a}(0)=1 for k,a>0.
All counts are finite. The upper bound n on each multiplicity follows from the weight n. -/
def ch04B (k a : ℕ) (n : ℤ) : ℤ := by
  classical
  exact if n < 0 then 0 else
    (Fintype.card {f : Fin (n.toNat + 1) → Fin (n.toNat + 1) //
      (f 0).val = 0 ∧
      (∑ i : Fin (n.toNat + 1), i.val * (f i).val) = n.toNat ∧
      (∀ i j : Fin (n.toNat + 1), j.val = i.val + 1 → (f i).val + (f j).val < k) ∧
      (∀ i : Fin (n.toNat + 1), i.val = 1 → (f i).val < a)} : ℤ)

end RamanujanLostNotebook.PartI

end


