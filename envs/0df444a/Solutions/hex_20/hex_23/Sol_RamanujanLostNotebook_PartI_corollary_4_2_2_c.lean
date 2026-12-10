-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:33.350521+00:00
-- url     : https://prove2.me/submissions/92a31f51-7298-4109-84e1-fdb9342a2462

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_c`

Title: Zero u coefficient at index 13.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch04U 13 = 0 := by
  classical
  let X : Polynomial ℤ := Polynomial.X
  let S (k : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range 14, X ^ (k * j)
  have hI : Finset.Icc (1 : ℕ) 13 =
      ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) := by decide
  have hR : Finset.range 14 =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) := by decide
  have hP : ch04ProductTrunc true 13 =
      (1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7 * S 8 * (1 - X ^ 9) * (1 - X ^ 11) * S 12 * S 13 := by
    norm_num [ch04ProductTrunc, hI, Finset.prod_insert, S, X] <;>
      (first | ac_rfl | ring)
  -- Work with exact polynomial congruences modulo X^14.
  let Low (a b : Polynomial ℤ) : Prop := ∃ t : Polynomial ℤ, a = b + X ^ 14 * t
  have hm {a b c d : Polynomial ℤ} (ha : Low a b) (hb : Low c d) :
      Low (a * c) (b * d) := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨b * v + d * u + X ^ 14 * u * v, ?_⟩
    rw [hu, hv]
    ring
  have ht {a b c : Polynomial ℤ} (ha : Low a b) (hb : Low b c) :
      Low a c := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u + v, ?_⟩
    rw [hu, hv]
    ring
  have hf1 : Low (1 - X ^ 1) (1 - X) := by
    refine ⟨0, ?_⟩
    simp
  have hf2 : Low (S 2) (1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12) := by
    refine ⟨1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hf3 : Low (S 3) (1 + X ^ 3 + X ^ 6 + X ^ 9 + X ^ 12) := by
    refine ⟨X + X ^ 4 + X ^ 7 + X ^ 10 + X ^ 13 + X ^ 16 + X ^ 19 + X ^ 22 + X ^ 25, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hf4 : Low (1 - X ^ 4) (1 - X ^ 4) := by
    refine ⟨0, ?_⟩
    simp
  have hf6 : Low (1 - X ^ 6) (1 - X ^ 6) := by
    refine ⟨0, ?_⟩
    simp
  have hf7 : Low (S 7) (1 + X ^ 7) := by
    refine ⟨1 + X ^ 7 + X ^ 14 + X ^ 21 + X ^ 28 + X ^ 35 + X ^ 42 + X ^ 49 + X ^ 56 + X ^ 63 + X ^ 70 + X ^ 77, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hf8 : Low (S 8) (1 + X ^ 8) := by
    refine ⟨X ^ 2 + X ^ 10 + X ^ 18 + X ^ 26 + X ^ 34 + X ^ 42 + X ^ 50 + X ^ 58 + X ^ 66 + X ^ 74 + X ^ 82 + X ^ 90, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hf9 : Low (1 - X ^ 9) (1 - X ^ 9) := by
    refine ⟨0, ?_⟩
    simp
  have hf11 : Low (1 - X ^ 11) (1 - X ^ 11) := by
    refine ⟨0, ?_⟩
    simp
  have hf12 : Low (S 12) (1 + X ^ 12) := by
    refine ⟨X ^ 10 + X ^ 22 + X ^ 34 + X ^ 46 + X ^ 58 + X ^ 70 + X ^ 82 + X ^ 94 + X ^ 106 + X ^ 118 + X ^ 130 + X ^ 142, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hf13 : Low (S 13) (1 + X ^ 13) := by
    refine ⟨X ^ 12 + X ^ 25 + X ^ 38 + X ^ 51 + X ^ 64 + X ^ 77 + X ^ 90 + X ^ 103 + X ^ 116 + X ^ 129 + X ^ 142 + X ^ 155, ?_⟩
    norm_num [S, hR, Finset.sum_insert] <;> ring
  have hs2 : Low ((1 - X) * (1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12))
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13) := by
    refine ⟨0, ?_⟩
    ring
  have hp2 : Low ((1 - X ^ 1) * S 2)
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13) :=
    ht (hm hf1 hf2) hs2
  have hs3 : Low ((1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13) * (1 + X ^ 3 + X ^ 6 + X ^ 9 + X ^ 12))
      (1 - X + X ^ 2 + X ^ 6 - X ^ 7 + X ^ 8 + X ^ 12 - X ^ 13) := by
    refine ⟨-X ^ 3 + X ^ 4 - X ^ 5 - X ^ 9 + X ^ 10 - X ^ 11, ?_⟩
    ring
  have hp3 : Low ((1 - X ^ 1) * S 2 * S 3)
      (1 - X + X ^ 2 + X ^ 6 - X ^ 7 + X ^ 8 + X ^ 12 - X ^ 13) :=
    ht (hm hp2 hf3) hs3
  have hs4 : Low ((1 - X + X ^ 2 + X ^ 6 - X ^ 7 + X ^ 8 + X ^ 12 - X ^ 13) * (1 - X ^ 4))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 - X ^ 13) := by
    refine ⟨-X ^ 2 + X ^ 3, ?_⟩
    ring
  have hp4 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 - X ^ 13) :=
    ht (hm hp3 hf4) hs4
  have hs6 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 - X ^ 13) * (1 - X ^ 6))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6) := by
    refine ⟨-1 + X ^ 2 - X ^ 3 + X ^ 5, ?_⟩
    ring
  have hp6 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6) :=
    ht (hm hp4 hf6) hs6
  have hs7 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6) * (1 + X ^ 7))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 - X ^ 13) := by
    refine ⟨0, ?_⟩
    ring
  have hp7 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7)
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 - X ^ 13) :=
    ht (hm hp6 hf7) hs7
  have hs8 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 - X ^ 13) * (1 + X ^ 8))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 + X ^ 10 - X ^ 11) := by
    refine ⟨-1 + X - X ^ 2 + X ^ 3 - X ^ 5 + X ^ 6 - X ^ 7, ?_⟩
    ring
  have hp8 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7 * S 8)
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 + X ^ 10 - X ^ 11) :=
    ht (hm hp7 hf8) hs8
  have hs9 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 + X ^ 10 - X ^ 11) * (1 - X ^ 9))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 + X ^ 13) := by
    refine ⟨-1 + X - X ^ 2 - X ^ 5 + X ^ 6, ?_⟩
    ring
  have hp9 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7 * S 8 * (1 - X ^ 9))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 + X ^ 13) :=
    ht (hm hp8 hf9) hs9
  have hs11 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 + X ^ 13) * (1 - X ^ 11))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12) := by
    refine ⟨X - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 7 - X ^ 7 + X ^ 8 + X ^ 8 - X ^ 10, ?_⟩
    ring
  have hp11 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7 * S 8 * (1 - X ^ 9) * (1 - X ^ 11))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12) :=
    ht (hm hp9 hf11) hs11
  have hs12 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12) * (1 + X ^ 12))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12 + X ^ 12 - X ^ 13) := by
    refine ⟨1 - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 + X ^ 8 - X ^ 9 - X ^ 9 - X ^ 9 + X ^ 10, ?_⟩
    ring
  have hp12 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7 * S 8 * (1 - X ^ 9) * (1 - X ^ 11) * S 12)
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12 + X ^ 12 - X ^ 13) :=
    ht (hm hp11 hf12) hs12
  have hs13 : Low ((1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12 + X ^ 12 - X ^ 13) * (1 + X ^ 13))
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12 + X ^ 12) := by
    refine ⟨-1 + X - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 8 + X ^ 9 + X ^ 9 - X ^ 10 - X ^ 10 - X ^ 10 + X ^ 11 + X ^ 11 - X ^ 12, ?_⟩
    ring
  have hp13 : Low ((1 - X ^ 1) * S 2 * S 3 * (1 - X ^ 4) * (1 - X ^ 6) * S 7 * S 8 * (1 - X ^ 9) * (1 - X ^ 11) * S 12 * S 13)
      (1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + X ^ 10 + X ^ 10 - X ^ 11 - X ^ 11 - X ^ 11 + X ^ 12 + X ^ 12) :=
    ht (hm hp12 hf13) hs13
  obtain ⟨t, h⟩ := hp13
  unfold ch04U
  rw [hP, h]
  norm_num [X, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul']
