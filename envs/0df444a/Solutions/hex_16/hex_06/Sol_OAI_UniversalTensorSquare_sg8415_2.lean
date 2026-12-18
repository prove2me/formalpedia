-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8415
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.742716+00:00
-- url     : https://prove2.me/submissions/737aed9a-4dc2-4479-b4a8-28a1fca8953e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,3,2,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
