-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:39.500204+00:00
-- url     : https://prove2.me/submissions/4fc5b832-4aa8-4392-9b57-7763e4e62e0f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_0e.Thm_OAI_UniversalTensorSquare_sg248
import Theorems.hex_22.hex_19.Thm_OAI_UniversalTensorSquare_sg839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,2,1] [7,3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg248 _root_.OAI.UniversalTensorSquare.sg839

end UniversalTensorSquare
end
end OAI
