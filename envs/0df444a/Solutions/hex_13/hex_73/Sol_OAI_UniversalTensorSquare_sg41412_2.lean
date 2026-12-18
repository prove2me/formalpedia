-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41412
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:49.513835+00:00
-- url     : https://prove2.me/submissions/5650e5ef-d833-4770-84d3-d56fec113c15

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_0e.hex_b8.Thm_OAI_UniversalTensorSquare_sg14557
import Theorems.hex_fd.hex_4d.Thm_OAI_UniversalTensorSquare_sg20713

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,8,8,4,3,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [8,5,5,5,5,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg14557
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20713

end UniversalTensorSquare
end
end OAI
