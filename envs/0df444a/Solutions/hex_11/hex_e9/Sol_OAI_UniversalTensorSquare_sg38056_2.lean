-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38056
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:55.404408+00:00
-- url     : https://prove2.me/submissions/e7b0708f-5e32-419f-b017-373a8f6097e7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_3a.hex_c6.Thm_OAI_UniversalTensorSquare_sg17428

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,6,5,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17428

end UniversalTensorSquare
end
end OAI
