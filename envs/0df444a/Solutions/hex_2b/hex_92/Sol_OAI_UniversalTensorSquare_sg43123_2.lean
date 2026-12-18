-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43123
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:22.245013+00:00
-- url     : https://prove2.me/submissions/b900edb3-daa1-4d21-a06a-f41e17c6b27c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_d3.hex_e9.Thm_OAI_UniversalTensorSquare_sg13699

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,8,7,7,4,3,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [8,4,3,3,3,2,2,2,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg20504
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13699

end UniversalTensorSquare
end
end OAI
