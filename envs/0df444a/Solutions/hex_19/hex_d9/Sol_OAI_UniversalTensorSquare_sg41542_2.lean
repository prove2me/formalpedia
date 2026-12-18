-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41542
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:36.243337+00:00
-- url     : https://prove2.me/submissions/f7ab27f4-efb6-4e7f-978d-e09c853bfb58

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_e1.Thm_OAI_UniversalTensorSquare_sg20766
import Theorems.hex_47.hex_4b.Thm_OAI_UniversalTensorSquare_sg16333

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,7,5,5,5,5,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20766 _root_.OAI.UniversalTensorSquare.sg16333

end UniversalTensorSquare
end
end OAI
