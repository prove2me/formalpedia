-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18915
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:06.884083+00:00
-- url     : https://prove2.me/submissions/85010f95-3faa-4b4f-87a1-1922268ee44a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_dc.Thm_OAI_UniversalTensorSquare_sg6468
import Theorems.hex_01.hex_45.Thm_OAI_UniversalTensorSquare_sg1755

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,4,3,2,2,1,1,1,1,1,1,1] [4,4,3,3,3,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6468 _root_.OAI.UniversalTensorSquare.sg1755

end UniversalTensorSquare
end
end OAI
