-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31492
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:20.471669+00:00
-- url     : https://prove2.me/submissions/d8640b0b-34c3-42ab-8e5d-7bafb8e58d4f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_e0.hex_15.Thm_OAI_UniversalTensorSquare_sg10377

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,7,6,4,4,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10377

end UniversalTensorSquare
end
end OAI
