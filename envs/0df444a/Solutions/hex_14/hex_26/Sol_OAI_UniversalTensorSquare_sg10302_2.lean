-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10302
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:46.488714+00:00
-- url     : https://prove2.me/submissions/aef17c0e-2023-48c3-94f4-d9cf25daa2b9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1335 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
