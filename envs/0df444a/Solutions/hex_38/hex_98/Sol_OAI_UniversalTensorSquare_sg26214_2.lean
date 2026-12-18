-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26214
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:04.801482+00:00
-- url     : https://prove2.me/submissions/1d43f715-01c7-4166-a9e4-93b4c75109a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_71.hex_5f.Thm_OAI_UniversalTensorSquare_sg10386

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,4,3,3,3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8415 _root_.OAI.UniversalTensorSquare.sg10386

end UniversalTensorSquare
end
end OAI
