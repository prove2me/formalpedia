-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26331
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:01.69206+00:00
-- url     : https://prove2.me/submissions/42b63cc8-39a7-4234-a1ad-a9a0ebe42cba

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_a0.hex_f8.Thm_OAI_UniversalTensorSquare_sg10495

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,3,3,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10495

end UniversalTensorSquare
end
end OAI
