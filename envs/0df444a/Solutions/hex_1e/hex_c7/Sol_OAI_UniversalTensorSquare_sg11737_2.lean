-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11737
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:44.097199+00:00
-- url     : https://prove2.me/submissions/e94f53ff-1bb6-4266-9c9d-65fdf255d47f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5e.hex_7f.Thm_OAI_UniversalTensorSquare_sg2633
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,1,1,1,1,1,1,1,1] [5,3,3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2633 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
