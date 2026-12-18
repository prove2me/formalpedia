-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34216
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:58.979406+00:00
-- url     : https://prove2.me/submissions/150f31db-b22a-4ce8-9888-b07c13cc9de9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_5d.hex_47.Thm_OAI_UniversalTensorSquare_sg17298

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,7,4,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17298

end UniversalTensorSquare
end
end OAI
