-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25701
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:36.873651+00:00
-- url     : https://prove2.me/submissions/b07d2ef6-d289-4ccd-b50b-52c09b0f2efc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_9d.hex_a0.Thm_OAI_UniversalTensorSquare_sg10294

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,3,3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10294

end UniversalTensorSquare
end
end OAI
