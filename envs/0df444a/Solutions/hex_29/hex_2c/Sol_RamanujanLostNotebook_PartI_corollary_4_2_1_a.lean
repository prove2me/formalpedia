-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T11:19:20.819627+00:00
-- url     : https://prove2.me/submissions/efae86ff-1f57-4ca8-92cb-48ea560b8544

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_1_a`

Title: Zero v coefficient at index 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch04V 2 = 0 := by
  have hI : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  have hR : Finset.range (2 + 1) = ({0, 1, 2} : Finset ℕ) := by decide
  have hp : ch04ProductTrunc false 2 =
      (1 + (Polynomial.X : Polynomial ℤ) - Polynomial.X ^ 3 - Polynomial.X ^ 4) := by
    norm_num [ch04ProductTrunc, hI, hR, Finset.prod_insert, Finset.sum_insert] <;> ring
  unfold ch04V
  rw [hp]
  norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
