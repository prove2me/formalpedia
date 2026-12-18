-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42019
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:02.78642+00:00
-- url     : https://prove2.me/submissions/ec28ec65-d361-41f3-b6e5-2f53f0258e02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_06.hex_a9.Thm_OAI_UniversalTensorSquare_sg13942

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,8,7,5,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,3,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20512
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13942

end UniversalTensorSquare
end
end OAI
