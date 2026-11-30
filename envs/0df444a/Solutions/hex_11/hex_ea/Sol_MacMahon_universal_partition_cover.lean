-- Prove2me | solution 1 for MacMahon.universal_partition_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:21:47.520254+00:00
-- url     : https://prove2.me/submissions/7338db03-d2cc-4b1f-a55d-053d53fb41f4

module
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Theorems.hex_8b.hex_b5.Thm_MacMahon_universal_corner
public import Theorems.hex_40.hex_01.Thm_MacMahon_partition_corner_support


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (a : Inventory) (h : Universal a) (b : Fin 10) :
    0 < ∑ p : Pair, winner b p * a p := by
  obtain ⟨p,hp,ha⟩ := universal_corner a h (partitionCorner b)
  have hw := partition_corner_support b p hp
  have hs : winner b p * a p ≤ ∑ q : Pair, winner b q * a q :=
    Finset.single_le_sum (f := fun q => winner b q * a q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hpos : 0 < winner b p * a p := by simpa only [hw, one_mul] using ha
  exact lt_of_lt_of_le hpos hs
end MacMahon
