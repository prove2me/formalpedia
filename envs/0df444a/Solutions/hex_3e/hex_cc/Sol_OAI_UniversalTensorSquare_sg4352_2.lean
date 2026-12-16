-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4352
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:19.532105+00:00
-- url     : https://prove2.me/submissions/8c982d00-264a-4ed1-933e-e58dbaf608ef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_89.hex_9e.Thm_OAI_UniversalTensorSquare_sg428
import Theorems.hex_ab.hex_42.Thm_OAI_UniversalTensorSquare_sg231

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg428 _root_.OAI.UniversalTensorSquare.sg231

end UniversalTensorSquare
end
end OAI
