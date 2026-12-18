-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26620
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:19.557806+00:00
-- url     : https://prove2.me/submissions/2c9364d3-1dad-4bd9-9a12-0ef12de49561

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_cb.hex_18.Thm_OAI_UniversalTensorSquare_sg10394

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,4,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10394

end UniversalTensorSquare
end
end OAI
