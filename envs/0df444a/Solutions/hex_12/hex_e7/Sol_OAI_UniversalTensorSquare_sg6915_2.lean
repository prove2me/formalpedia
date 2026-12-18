-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6915
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:30.536724+00:00
-- url     : https://prove2.me/submissions/2b4a8175-93cf-4a2d-bd3d-2fb65d105893

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [4,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg999 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
