-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:06.630162+00:00
-- url     : https://prove2.me/submissions/da167d45-2f33-4a88-8d84-6058a01488a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_d2.hex_a3.Thm_OAI_UniversalTensorSquare_sg18750

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,7,6,5,4,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18750

end UniversalTensorSquare
end
end OAI
