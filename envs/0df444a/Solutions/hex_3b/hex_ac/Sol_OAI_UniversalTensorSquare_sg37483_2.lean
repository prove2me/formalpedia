-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37483
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:32.244475+00:00
-- url     : https://prove2.me/submissions/c0391061-0f5c-45d9-8f96-4f4a5acdbec6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_00.hex_84.Thm_OAI_UniversalTensorSquare_sg17405

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,8,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17405

end UniversalTensorSquare
end
end OAI
