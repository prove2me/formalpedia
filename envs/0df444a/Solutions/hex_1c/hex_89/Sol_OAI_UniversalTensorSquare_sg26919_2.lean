-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26919
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:41.866593+00:00
-- url     : https://prove2.me/submissions/b174146f-5e18-47dc-bf9c-53ff9ab0e9c2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_a8.hex_cb.Thm_OAI_UniversalTensorSquare_sg9527

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,6,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8730 _root_.OAI.UniversalTensorSquare.sg9527

end UniversalTensorSquare
end
end OAI
