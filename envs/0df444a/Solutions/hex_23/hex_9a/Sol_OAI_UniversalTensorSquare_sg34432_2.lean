-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34432
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:19.735942+00:00
-- url     : https://prove2.me/submissions/43bf3793-e30c-4ee7-a80a-1308814f7074

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6a.hex_44.Thm_OAI_UniversalTensorSquare_sg15672
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_a1.hex_08.Thm_OAI_UniversalTensorSquare_sg14576

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,8,4,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,1,1,1,1,1,1,1,1,1] [5,5,5,5,4,3,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15672 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14576

end UniversalTensorSquare
end
end OAI
