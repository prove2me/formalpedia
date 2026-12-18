-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40940
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:51.21038+00:00
-- url     : https://prove2.me/submissions/9cd713ce-2dbb-41e0-8ac5-0e25901f5c92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_dd.hex_18.Thm_OAI_UniversalTensorSquare_sg15646
import Theorems.hex_55.hex_bd.Thm_OAI_UniversalTensorSquare_sg17218

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,7,7,7,3,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [6,5,3,3,3,3,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15646
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg17218

end UniversalTensorSquare
end
end OAI
