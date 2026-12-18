-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31394
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:52.657079+00:00
-- url     : https://prove2.me/submissions/45d7e7a1-f4c8-4c9a-88a7-c4b54c8ac521

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_b9.hex_99.Thm_OAI_UniversalTensorSquare_sg10002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg10002

end UniversalTensorSquare
end
end OAI
