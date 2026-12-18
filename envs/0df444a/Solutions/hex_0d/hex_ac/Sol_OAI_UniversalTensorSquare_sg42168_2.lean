-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42168
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:19.123872+00:00
-- url     : https://prove2.me/submissions/402d2927-0a0f-4981-be27-4b7cd3033124

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_cc.Thm_OAI_UniversalTensorSquare_sg11748
import Theorems.hex_d0.hex_b7.Thm_OAI_UniversalTensorSquare_sg120
import Theorems.hex_22.hex_b1.Thm_OAI_UniversalTensorSquare_sg16705

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,7,7,6,4,4,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [9,8,2,2,2,1,1,1,1,1,1,1,1] [7,4,2,2,2,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11748 _root_.OAI.UniversalTensorSquare.sg120
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16705

end UniversalTensorSquare
end
end OAI
