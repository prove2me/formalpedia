-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6945
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:35.304027+00:00
-- url     : https://prove2.me/submissions/5e5e43c4-7443-4754-9de8-a5285a477625

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg999 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
