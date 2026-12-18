-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24945
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:21.486755+00:00
-- url     : https://prove2.me/submissions/b09154ee-c5b6-4771-a6a3-a2cd553aaff1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_2d.hex_dc.Thm_OAI_UniversalTensorSquare_sg7250
import Theorems.hex_66.hex_a2.Thm_OAI_UniversalTensorSquare_sg9898

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,2,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7250
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9898

end UniversalTensorSquare
end
end OAI
