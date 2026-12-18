-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33112
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:29.674105+00:00
-- url     : https://prove2.me/submissions/b2bc6882-72f1-4f51-aaac-a811a62bf3fc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_28.hex_f2.Thm_OAI_UniversalTensorSquare_sg17265

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,7,4,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20510 _root_.OAI.UniversalTensorSquare.sg17265

end UniversalTensorSquare
end
end OAI
