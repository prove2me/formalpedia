-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_5_2_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:34:33.52904+00:00
-- url     : https://prove2.me/submissions/7884389b-47fd-46fa-8c39-44901e9c8af9

import Definitions.hex_f7.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05G
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
import Mathlib
import Theorems.hex_35.hex_65.Thm_RamanujanLostNotebook_PartI_theorem_5_2_2_a

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_5_2_2_b`

Title: Uniform restricted counts in the coprime case.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Theorem 5.2.2, p. 128, Theorem 5.2.2, final assertion.
Follows from: `theorem_5_2_2_a` with the gcd-class condition discharged by `Nat.Coprime.gcd_eq_one`
and `one_dvd`.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (hcop : Nat.Coprime r m)
    (j : ℕ) (hj : j < m) :
    (ch05G m r j).card = (ch05G m r 0).card := by
  exact theorem_5_2_2_a r m j 0 hr hm hj hm
    (Or.inl (by rw [Nat.Coprime.gcd_eq_one hcop]; exact one_dvd _))
