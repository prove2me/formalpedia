-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9970
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:39.700482+00:00
-- url     : https://prove2.me/submissions/55b2cc4f-4aef-4b75-9598-46021643e082

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_45.Thm_OAI_UniversalTensorSquare_sg525
import Theorems.hex_90.hex_2a.Thm_OAI_UniversalTensorSquare_sg2374

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,6,5,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg525 _root_.OAI.UniversalTensorSquare.sg2374

end UniversalTensorSquare
end
end OAI
