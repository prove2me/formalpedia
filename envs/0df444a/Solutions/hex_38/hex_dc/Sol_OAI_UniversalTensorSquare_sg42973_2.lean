-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42973
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:22.631583+00:00
-- url     : https://prove2.me/submissions/ccb4b1bf-5671-4e85-86ce-cf66b33a7041

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_f8.hex_c2.Thm_OAI_UniversalTensorSquare_sg14231

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,8,7,7,4,4,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [8,4,3,3,3,3,3,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg20498
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14231

end UniversalTensorSquare
end
end OAI
