-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:22.306205+00:00
-- url     : https://prove2.me/submissions/10754bf4-63f6-4f29-baba-cf7d80c1cb21

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7f.hex_25.Thm_OAI_UniversalTensorSquare_sg20658
import Theorems.hex_91.hex_e0.Thm_OAI_UniversalTensorSquare_sg16652

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,9,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20658 _root_.OAI.UniversalTensorSquare.sg16652

end UniversalTensorSquare
end
end OAI
