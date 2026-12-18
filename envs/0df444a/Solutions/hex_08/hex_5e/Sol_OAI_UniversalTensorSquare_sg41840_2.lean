-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41840
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:12.24826+00:00
-- url     : https://prove2.me/submissions/c8cfa12e-7ed3-49ca-a369-bc1309881afa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg20728
import Theorems.hex_0d.hex_22.Thm_OAI_UniversalTensorSquare_sg16399

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,8,5,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20728 _root_.OAI.UniversalTensorSquare.sg16399

end UniversalTensorSquare
end
end OAI
