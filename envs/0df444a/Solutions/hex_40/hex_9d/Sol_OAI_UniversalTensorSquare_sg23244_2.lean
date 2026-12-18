-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23244
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:28.712495+00:00
-- url     : https://prove2.me/submissions/4f4a2f6a-4210-478f-8907-4c63d476eb65

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_f5.Thm_OAI_UniversalTensorSquare_sg511
import Theorems.hex_53.hex_e9.Thm_OAI_UniversalTensorSquare_sg14414
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,8,4,3,2,2,2,2,2,1,1] [9,6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg511 _root_.OAI.UniversalTensorSquare.sg14414
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
