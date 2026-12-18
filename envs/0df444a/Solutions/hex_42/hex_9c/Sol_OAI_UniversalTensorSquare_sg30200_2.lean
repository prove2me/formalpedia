-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30200
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:48.287471+00:00
-- url     : https://prove2.me/submissions/181bcd85-6d1f-40f5-949e-9fee4ecd0d0d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_4e.hex_ef.Thm_OAI_UniversalTensorSquare_sg10362

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,4,3,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10362

end UniversalTensorSquare
end
end OAI
