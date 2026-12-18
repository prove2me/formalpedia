-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31795
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:05.137593+00:00
-- url     : https://prove2.me/submissions/08207767-ea31-4f65-a460-5309459f2862

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71
import Theorems.hex_85.hex_20.Thm_OAI_UniversalTensorSquare_sg21139

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,12,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [4,4,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg71
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21139

end UniversalTensorSquare
end
end OAI
