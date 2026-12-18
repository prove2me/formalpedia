-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22637
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.905733+00:00
-- url     : https://prove2.me/submissions/22fbf766-55da-49a8-96f7-a7ec953a0e8b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d6.hex_60.Thm_OAI_UniversalTensorSquare_sg6022
import Theorems.hex_41.hex_37.Thm_OAI_UniversalTensorSquare_sg427
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_9f.hex_60.Thm_OAI_UniversalTensorSquare_sg166

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,5,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,3,2,2,2,2,2,1,1] [13,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6022 _root_.OAI.UniversalTensorSquare.sg427
  have h34 : RowSquare [5,5,1] [6,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg166
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI
