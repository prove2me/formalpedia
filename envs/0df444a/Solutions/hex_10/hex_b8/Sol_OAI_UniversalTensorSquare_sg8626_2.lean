-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8626
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:38.474315+00:00
-- url     : https://prove2.me/submissions/ae9cb628-d0d9-4bd0-a63d-770438031c5b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
