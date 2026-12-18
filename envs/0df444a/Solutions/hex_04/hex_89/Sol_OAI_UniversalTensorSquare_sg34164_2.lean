-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34164
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:40.597261+00:00
-- url     : https://prove2.me/submissions/54ba5103-8da1-4fef-90bc-71e623542663

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_f8.Thm_OAI_UniversalTensorSquare_sg18915
import Theorems.hex_78.hex_a1.Thm_OAI_UniversalTensorSquare_sg19651

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,6,4,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18915 _root_.OAI.UniversalTensorSquare.sg19651

end UniversalTensorSquare
end
end OAI
