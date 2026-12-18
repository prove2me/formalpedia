-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35464
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:10.023716+00:00
-- url     : https://prove2.me/submissions/3f89f00a-acaa-49ed-bc80-24773ab2ec24

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_f0.Thm_OAI_UniversalTensorSquare_sg20758
import Theorems.hex_86.hex_94.Thm_OAI_UniversalTensorSquare_sg16266

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,11,8,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20758 _root_.OAI.UniversalTensorSquare.sg16266

end UniversalTensorSquare
end
end OAI
