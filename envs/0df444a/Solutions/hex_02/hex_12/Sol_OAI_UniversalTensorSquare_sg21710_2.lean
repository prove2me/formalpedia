-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21710
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:49.597479+00:00
-- url     : https://prove2.me/submissions/3a1cd241-add2-4065-b847-d7e2d9327d2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_7b.hex_67.Thm_OAI_UniversalTensorSquare_sg7362

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,5,5,5,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7362

end UniversalTensorSquare
end
end OAI
