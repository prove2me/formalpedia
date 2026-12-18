-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24354
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:45.443517+00:00
-- url     : https://prove2.me/submissions/1058b09c-e58b-417a-bbc1-c82010753ce0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_f9.hex_1c.Thm_OAI_UniversalTensorSquare_sg9794

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,5,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9794

end UniversalTensorSquare
end
end OAI
