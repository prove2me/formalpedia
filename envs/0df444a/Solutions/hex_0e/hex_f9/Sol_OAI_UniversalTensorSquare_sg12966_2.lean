-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12966
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:05.587032+00:00
-- url     : https://prove2.me/submissions/9deea3c5-982b-4f3f-9078-dd301441bc00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_0b.Thm_OAI_UniversalTensorSquare_sg435
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_6b.hex_41.Thm_OAI_UniversalTensorSquare_sg2072

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,4,1,1,1,1,1] [7,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg435 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2072

end UniversalTensorSquare
end
end OAI
