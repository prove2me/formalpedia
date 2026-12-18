-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12825
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.710101+00:00
-- url     : https://prove2.me/submissions/9320cdef-4483-42ef-8357-baf6d2a73f79

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d5.hex_90.Thm_OAI_UniversalTensorSquare_sg4504
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,1,1,1,1,1,1,1,1,1,1] [6,5,5,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4504 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
