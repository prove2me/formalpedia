-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10306
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:12.726659+00:00
-- url     : https://prove2.me/submissions/9ffbf4cc-8d1c-48d3-a327-42ab400315a3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1336 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
