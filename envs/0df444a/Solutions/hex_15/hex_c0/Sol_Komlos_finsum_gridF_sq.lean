-- Prove2me | solution 1 for Komlos.finsum_gridF_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:54:21.825088+00:00
-- url     : https://prove2.me/submissions/51ffdeaa-f527-4965-b606-1d5d572d2db7

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_1a.hex_b1.Thm_Komlos_gridZ_pos
public import Theorems.hex_56.hex_07.Thm_Komlos_support_gridF_subset

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {N : ℕ} (hN : 0 < N) : ∑ᶠ j, gridF N j ^ 2 = 1 := by
  rw [finsum_eq_sum_of_support_subset (s := Icc (-(gridM N : ℤ)) (gridM N)) _ ?_]
  · simp_rw [gridF, div_pow, Real.sq_sqrt (gridZ_pos hN).le]
    rw [← sum_div, ← gridZ, div_self (gridZ_pos hN).ne']
  · rw [Function.support_pow _ two_ne_zero]
    exact support_gridF_subset N
end Komlos
