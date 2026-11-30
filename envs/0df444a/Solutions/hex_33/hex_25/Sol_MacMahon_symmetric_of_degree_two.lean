-- Prove2me | solution 1 for MacMahon.symmetric_of_degree_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:07.564364+00:00
-- url     : https://prove2.me/submissions/ce393225-0cc4-4350-96cf-2c4419ae37b2

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Theorems.hex_24.hex_37.Thm_MacMahon_entry_le_row

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (a : Inventory)
    (hr : ∀ i, row a i = 2) (hc : ∀ i, col a i = 2)
    (hb : ∀ i j, a (j,i) ≤ 2 * a (i,j)) : ∀ i j, a (i,j) = a (j,i) := by
  have ht : ∀ i j, a (i,j) = 2 → a (j,i) = 2 := by
    intro i j hij
    have hzero : ∀ k, k ≠ j → a (k,i) = 0 := by
      intro k hkj
      have hsum : a (i,j) + a (i,k) ≤ row a i :=
        Finset.add_le_sum (f := fun j => a (i,j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          (Finset.mem_univ k) hkj.symm
      have := hb i k
      rw [hr i, hij] at hsum
      omega
    have hsum : col a i = a (j,i) :=
      Finset.sum_eq_single j (fun k _ hk => hzero k hk) (by simp)
    have := hc i
    omega
  intro i j
  have hi := entry_le_row a i j
  have hj := entry_le_row a j i
  rw [hr i] at hi
  rw [hr j] at hj
  have hb1 := hb i j
  have hb2 := hb j i
  have ht1 := ht i j
  have ht2 := ht j i
  omega
end MacMahon
