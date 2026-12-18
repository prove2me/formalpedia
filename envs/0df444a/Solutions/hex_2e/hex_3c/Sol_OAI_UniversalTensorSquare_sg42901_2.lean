-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42901
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:20.026378+00:00
-- url     : https://prove2.me/submissions/fb6070f3-0c12-4023-865d-c15f03b2e304

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_5d.hex_da.Thm_OAI_UniversalTensorSquare_sg13683

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,7,7,6,6,4,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [8,4,4,4,3,3,2,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg20518
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13683

end UniversalTensorSquare
end
end OAI
