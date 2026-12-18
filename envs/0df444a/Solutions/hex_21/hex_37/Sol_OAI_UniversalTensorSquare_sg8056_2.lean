-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8056
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:03.515354+00:00
-- url     : https://prove2.me/submissions/1b879555-5acf-4c23-bb40-ab93f5b0a204

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_86.hex_48.Thm_OAI_UniversalTensorSquare_sg2435

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,2,2,2,2,1,1,1,1,1,1,1] [7,6,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [5,3] [3,3,2] 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg2435

end UniversalTensorSquare
end
end OAI
