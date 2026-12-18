-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10379
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:33.615174+00:00
-- url     : https://prove2.me/submissions/7cea773d-20b6-4e7e-b8f5-f5a302d433d9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_b1.hex_84.Thm_OAI_UniversalTensorSquare_sg6952

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6952

end UniversalTensorSquare
end
end OAI
