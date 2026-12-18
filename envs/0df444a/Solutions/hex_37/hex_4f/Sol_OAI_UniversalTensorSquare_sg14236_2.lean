-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:36.867068+00:00
-- url     : https://prove2.me/submissions/eb97e44a-471d-4227-a9f5-95c8c6e8b8db

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9f.hex_40.Thm_OAI_UniversalTensorSquare_sg4987
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,3,2,2,1,1,1,1,1,1,1,1,1,1] [6,6,4,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4987 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
