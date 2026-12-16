-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:33.176976+00:00
-- url     : https://prove2.me/submissions/5754d80f-530e-47e8-a82a-a789fdba7457

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_70.hex_68.Thm_OAI_UniversalTensorSquare_sg798

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [9,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg798

end UniversalTensorSquare
end
end OAI
