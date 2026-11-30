-- Prove2me | solution 1 for MacMahon.reverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:01.091276+00:00
-- url     : https://prove2.me/submissions/82ca2e1f-a698-46fa-b6cd-220920fd192b

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_b0.hex_e3.Thm_MacMahon_universal_pair_bound
public import Theorems.hex_bb.hex_59.Thm_MacMahon_rows_two
public import Theorems.hex_73.hex_1c.Thm_MacMahon_cols_two

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (ht : total a = 12) : ∀ i j, a (j,i) ≤ 2*a (i,j) := by
  intro i j
  by_cases hij : i = j
  · subst j; omega
  have := universal_pair_bound a hz h i j hij
  rw [rows_two a hz h ht i, cols_two a hz h ht j, ht] at this
  omega
end MacMahon
