-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T12:57:09.004345+00:00
-- url     : https://prove2.me/submissions/c26d3185-f792-417b-9180-d6461cbf34db

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_1_c`

Title: Zero v coefficient at index 9.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch04V 9 = 0 := by
  classical
  let X : Polynomial ℤ := Polynomial.X
  let S (k : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range 10, X ^ (k*j)
  have hI : Finset.Icc (1 : ℕ) 9 =
      ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
  have hR : Finset.range 10 =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
  have hP : ch04ProductTrunc false 9 =
      (S 1 * (1 - X^2)) * (S 4 * (1 - X^8)) *
      (S 6 * (1 - X^3)) * (S 9 * (1 - X^7)) := by
    norm_num [ch04ProductTrunc, hI, Finset.prod_insert, S, X] <;>
      (first | ac_rfl | ring)
  -- Equality through degree nine, witnessed by a multiple of X^10.
  let Low (a b : Polynomial ℤ) : Prop := ∃ t : Polynomial ℤ, a = b + X^10*t
  have hm {a b c d : Polynomial ℤ} (ha : Low a b) (hb : Low c d) :
      Low (a*c) (b*d) := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨b*v + d*u + X^10*u*v, ?_⟩
    rw [hu, hv]
    ring
  have hA : Low (S 1 * (1 - X^2)) (1 + X) := by
    refine ⟨-1-X, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hB : Low (S 4 * (1 - X^8)) (1 + X^4) := by
    refine ⟨-X^30-X^34, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hC : Low (S 6 * (1 - X^3)) (1-X^3+X^6-X^9) := by
    refine ⟨X^2-X^5+X^8-X^11+X^14-X^17+X^20-X^23+
      X^26-X^29+X^32-X^35+X^38-X^41+X^44-X^47, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hD : Low (S 9 * (1 - X^7)) (1-X^7+X^9) := by
    refine ⟨-X^6+X^8-X^15+X^17-X^24+X^26-X^33+X^35-
      X^42+X^44-X^51+X^53-X^60+X^62-X^69+X^71-X^78, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  obtain ⟨t, ht⟩ := hm (hm (hm hA hB) hC) hD
  have hlow :
      (1+X)*(1+X^4)*(1-X^3+X^6-X^9)*(1-X^7+X^9) =
      (1+X-X^3+X^5+X^6-X^7-X^8-X^8) +
        X^10 * (1+1+X-X^2-X^2-X^3-X^3+X^5+X^5+X^6-X^7-
          X^8-X^8+X^10+X^10+X^11-X^12-X^13) := by
    ring
  unfold ch04V
  rw [hP, ht, hlow]
  norm_num [X, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow_mul']
