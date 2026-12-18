-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23424
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:35.504509+00:00
-- url     : https://prove2.me/submissions/d224db4f-ae06-40fd-85b4-9b446ae37e96

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_54.hex_5e.Thm_OAI_UniversalTensorSquare_sg6147
import Theorems.hex_4c.hex_03.Thm_OAI_UniversalTensorSquare_sg7765

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6147 _root_.OAI.UniversalTensorSquare.sg7765

end UniversalTensorSquare
end
end OAI
