-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13084
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:02.46966+00:00
-- url     : https://prove2.me/submissions/8ac1d802-373c-49f7-99a3-2c40d8e5f762

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_a9.hex_46.Thm_OAI_UniversalTensorSquare_sg1162
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,5,3,3,3,2,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [6,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1162
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
