-- Prove2me | solution 1 for Scott1980.Neighborhood.recDecidable_presentedIntervals_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:48.352555+00:00
-- url     : https://prove2.me/submissions/417ca6da-e604-4984-b0b4-9dd84ea0c144

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_de.hex_20.Thm_Scott1980_Neighborhood_primrec_qpNonemptyChar
import Theorems.hex_07.hex_fb.Thm_Scott1980_Neighborhood_qpNonemptyChar_le_one
import Theorems.hex_9a.hex_90.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_nonempty_iff
import Theorems.hex_07.hex_7e.Thm_Domain_Recursive_RecDecidable_of_zero_one_char


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution :
    RecDecidable (fun c => (presentedIntervals (decodeQPairList c)).Nonempty) :=
  RecDecidable.of_zero_one_char primrec_qpNonemptyChar
    (fun c => by have := qpNonemptyChar_le_one c; omega)
    presentedIntervals_decodeQPairList_nonempty_iff
end Scott1980.Neighborhood
