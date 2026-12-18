-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10224
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:58.398525+00:00
-- url     : https://prove2.me/submissions/d91a3caa-2a48-4b53-a712-5e4ef2af2580

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,4,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1331 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
