-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39511
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:57.305506+00:00
-- url     : https://prove2.me/submissions/7c039855-759f-4106-a9f9-63185cf5f15f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_cc.Thm_OAI_UniversalTensorSquare_sg11748
import Theorems.hex_fc.hex_da.Thm_OAI_UniversalTensorSquare_sg151
import Theorems.hex_8c.hex_d5.Thm_OAI_UniversalTensorSquare_sg16159

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,8,3,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,8,2,2,1,1,1,1,1,1,1,1,1] [6,5,2,2,2,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11748 _root_.OAI.UniversalTensorSquare.sg151
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16159

end UniversalTensorSquare
end
end OAI
