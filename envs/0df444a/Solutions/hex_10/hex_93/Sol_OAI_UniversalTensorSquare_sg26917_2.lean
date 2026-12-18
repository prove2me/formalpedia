-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26917
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:41.912628+00:00
-- url     : https://prove2.me/submissions/3c882113-dc87-4066-86c3-4106b1a4e616

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_e5.hex_e7.Thm_OAI_UniversalTensorSquare_sg10225

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,6,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10225

end UniversalTensorSquare
end
end OAI
