-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:18.767618+00:00
-- url     : https://prove2.me/submissions/7e5ee612-b5c2-424d-9103-333ed9b57516

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_d0.Thm_OAI_UniversalTensorSquare_sg356
import Theorems.hex_22.hex_d5.Thm_OAI_UniversalTensorSquare_sg11697
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,6,6,3,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,2,1,1,1,1,1,1,1,1,1,1] [10,6,4,3,3,3,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg356 _root_.OAI.UniversalTensorSquare.sg11697
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15610

end UniversalTensorSquare
end
end OAI
