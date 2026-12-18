-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:02.085578+00:00
-- url     : https://prove2.me/submissions/f6e8d86b-b536-4d98-9bf7-37e2937e94d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_8a.hex_6f.Thm_OAI_UniversalTensorSquare_sg236
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,4,3,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
