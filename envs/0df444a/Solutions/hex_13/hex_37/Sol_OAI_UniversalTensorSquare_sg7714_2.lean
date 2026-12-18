-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7714
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:03.213488+00:00
-- url     : https://prove2.me/submissions/ce9d4b9d-eae3-4ea0-92e3-6b2e240ab7ad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_50.hex_3b.Thm_OAI_UniversalTensorSquare_sg1348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg1348

end UniversalTensorSquare
end
end OAI
