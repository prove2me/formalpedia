-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25706
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:37.200864+00:00
-- url     : https://prove2.me/submissions/280e083d-ccb6-4497-9d95-f5a74232939a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_98.hex_68.Thm_OAI_UniversalTensorSquare_sg8441
import Theorems.hex_4e.hex_67.Thm_OAI_UniversalTensorSquare_sg10217

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,4,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8441 _root_.OAI.UniversalTensorSquare.sg10217

end UniversalTensorSquare
end
end OAI
