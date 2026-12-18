-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26694
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:16.190217+00:00
-- url     : https://prove2.me/submissions/46dac6d7-e50d-4b92-8f6c-d1f20084e633

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_96.hex_d6.Thm_OAI_UniversalTensorSquare_sg10220

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,5,5,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10220

end UniversalTensorSquare
end
end OAI
