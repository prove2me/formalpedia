-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10398
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:46.67951+00:00
-- url     : https://prove2.me/submissions/a5fb46f8-641c-49d3-9982-0db0ba081e16

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,6,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1335 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
