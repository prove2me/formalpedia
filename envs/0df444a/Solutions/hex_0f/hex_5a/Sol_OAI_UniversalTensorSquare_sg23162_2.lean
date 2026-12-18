-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23162
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:14.21316+00:00
-- url     : https://prove2.me/submissions/0051f19d-a5da-44d2-a3f2-ff688b5a397f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_5e.hex_63.Thm_OAI_UniversalTensorSquare_sg7366

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,6,3,3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7366

end UniversalTensorSquare
end
end OAI
