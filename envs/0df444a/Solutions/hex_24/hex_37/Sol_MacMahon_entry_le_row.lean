-- Prove2me | solution 1 for MacMahon.entry_le_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:30.163781+00:00
-- url     : https://prove2.me/submissions/f2adbf6f-e5b6-4c3f-b980-13fd0d801444

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (a : Inventory) (i j : Label) : a (i,j) ≤ row a i :=
  Finset.single_le_sum (f := fun j => a (i,j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
end MacMahon
