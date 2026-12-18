-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26237
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:04.778482+00:00
-- url     : https://prove2.me/submissions/14862300-9b45-4267-b2fc-ae305ea1a8fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_19.hex_d0.Thm_OAI_UniversalTensorSquare_sg10405

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,4,3,3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10405

end UniversalTensorSquare
end
end OAI
