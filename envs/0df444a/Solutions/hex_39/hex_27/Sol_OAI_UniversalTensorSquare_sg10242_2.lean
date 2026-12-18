-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10242
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:41.728495+00:00
-- url     : https://prove2.me/submissions/315845f8-1f5b-4cd9-90a7-31a05b4d4580

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,5,4,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1332 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
