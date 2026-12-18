-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:41.718717+00:00
-- url     : https://prove2.me/submissions/54485421-a3ac-493d-83e2-040aa0126b18

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_24.Thm_OAI_UniversalTensorSquare_sg1329
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,5,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1329 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
