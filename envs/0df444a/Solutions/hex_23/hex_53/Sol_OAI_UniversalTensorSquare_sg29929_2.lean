-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29929
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:49.281623+00:00
-- url     : https://prove2.me/submissions/ea5e3b7f-7ce6-43f0-8f4e-623f1478eee4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_7e.hex_18.Thm_OAI_UniversalTensorSquare_sg7247
import Theorems.hex_a0.hex_e4.Thm_OAI_UniversalTensorSquare_sg9688

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,6,6,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,4,4,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7247
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9688

end UniversalTensorSquare
end
end OAI
