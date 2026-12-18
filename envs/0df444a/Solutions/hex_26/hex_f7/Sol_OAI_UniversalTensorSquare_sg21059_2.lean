-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21059
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:31.533699+00:00
-- url     : https://prove2.me/submissions/7bc4ff5a-3881-43f1-9506-9a6eb30ac1fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fb.hex_a9.Thm_OAI_UniversalTensorSquare_sg14713
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,3,2,2,1,1,1,1,1,1,1,1,1,1] [8,8,6,6,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14713 _root_.OAI.UniversalTensorSquare.sg13

end UniversalTensorSquare
end
end OAI
