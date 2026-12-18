-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:21.276484+00:00
-- url     : https://prove2.me/submissions/0deb4a58-2ef4-44be-86ff-1da861894245

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_33.hex_03.Thm_OAI_UniversalTensorSquare_sg61

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [9,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,2,1] [3,2,1,1] 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg61

end UniversalTensorSquare
end
end OAI
