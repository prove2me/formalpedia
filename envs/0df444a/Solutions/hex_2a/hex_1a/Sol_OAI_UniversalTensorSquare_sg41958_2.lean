-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41958
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:25.644059+00:00
-- url     : https://prove2.me/submissions/f0ee66f8-cbfe-4317-ae79-074b99fc1556

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_7e.hex_4a.Thm_OAI_UniversalTensorSquare_sg17735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,7,7,5,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17735

end UniversalTensorSquare
end
end OAI
