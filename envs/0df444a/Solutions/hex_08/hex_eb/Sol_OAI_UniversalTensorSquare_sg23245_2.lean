-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23245
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:14.967934+00:00
-- url     : https://prove2.me/submissions/13c1ca18-8644-4b5f-beb7-85b531e86c28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_92.Thm_OAI_UniversalTensorSquare_sg7483
import Theorems.hex_9d.hex_6c.Thm_OAI_UniversalTensorSquare_sg6276

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7483 _root_.OAI.UniversalTensorSquare.sg6276

end UniversalTensorSquare
end
end OAI
