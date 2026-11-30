-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splitDet_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:49:32.157882+00:00
-- url     : https://prove2.me/submissions/b9d2c1f7-1bb6-4d06-8484-cce39707f603

import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
import Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
import Theorems.hex_ef.hex_34.Thm_ColomboGeneralK2_Odd_pairedSplitNonnegative_of_threshold

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m p : Nat}
    (hm : 2 ≤ m) (hmp : m - 2 ≤ p)
    {x : Fin (2 * m) → Real} (hx : StrictMono x)
    {s u : Fin m → Real} (hs : StrictMono s) (hu : StrictMono u)
    (hpair : Paired s u) :
    0 ≤ splitDet p x s u :=
  pairedSplitNonnegative_of_threshold hm hmp hx s u hs hu hpair
end ColomboGeneralK2.Odd
