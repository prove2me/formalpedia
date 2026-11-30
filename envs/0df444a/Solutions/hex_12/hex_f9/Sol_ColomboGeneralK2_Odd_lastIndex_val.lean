-- Prove2me | solution 1 for ColomboGeneralK2.Odd.lastIndex_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:19.027433+00:00
-- url     : https://prove2.me/submissions/c81a6e45-1be7-4c3c-af69-00b2dc1ae4bf

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (hm : 0 < m) :
    (lastIndex hm : Nat) = m - 1 := rfl
end ColomboGeneralK2.Odd
