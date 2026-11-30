-- Prove2me | solution 1 for NUS.proper_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:33:36.999603+00:00
-- url     : https://prove2.me/submissions/69521c14-bc41-4300-866f-e7cba56dd718

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} {i j : V} {ν : Multiset V}
    (h : IsProperDeparture i j ν) : ∃ a b, ν = {a, b} :=
  Multiset.card_eq_two.mp h.2.2
end NUS
