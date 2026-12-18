-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24586
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:19.978777+00:00
-- url     : https://prove2.me/submissions/7e362741-1b9d-4410-8ce6-0423b6d941eb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_b4.hex_89.Thm_OAI_UniversalTensorSquare_sg7243
import Theorems.hex_95.hex_fa.Thm_OAI_UniversalTensorSquare_sg9836

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,4,4,3,3,3,2,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,3,3,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7243
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9836

end UniversalTensorSquare
end
end OAI
