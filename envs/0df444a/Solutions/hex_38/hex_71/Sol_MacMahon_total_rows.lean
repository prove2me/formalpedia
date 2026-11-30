-- Prove2me | solution 1 for MacMahon.total_rows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:58:26.355786+00:00
-- url     : https://prove2.me/submissions/1d679a7d-23e8-4f52-b82b-e302120a9bf7

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) : total a = ∑ i, row a i := by
  simp [total, row, Fintype.sum_prod_type]
end MacMahon
