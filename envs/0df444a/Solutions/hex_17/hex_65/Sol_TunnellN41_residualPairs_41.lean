-- Prove2me | solution 1 for TunnellN41.residualPairs_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:48:09.602655+00:00
-- url     : https://prove2.me/submissions/aa00f323-0fb2-4593-abb3-a61f4e11edf6

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_49.hex_07.Thm_TunnellN41_pair1
import Theorems.hex_46.hex_e0.Thm_TunnellN41_pair2
import Theorems.hex_4d.hex_d8.Thm_TunnellN41_pair3
import Theorems.hex_4d.hex_f9.Thm_TunnellN41_pair4

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution :
    (tunnellMap41 source1).1 = (4, 3, 0) ∧
      (tunnellMap41 source2).1 = (4, -3, 0) ∧
      (tunnellMap41 source3).1 = (0, -3, 1) ∧
      (tunnellMap41 source4).1 = (0, -3, -1) :=
  ⟨pair1, pair2, pair3, pair4⟩
end TunnellN41
