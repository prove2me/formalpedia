-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13708
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.332964+00:00
-- url     : https://prove2.me/submissions/88f55e01-9a31-4a70-8a45-229f71a6befa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_73.hex_38.Thm_OAI_UniversalTensorSquare_sg3655
import Theorems.hex_5c.hex_71.Thm_OAI_UniversalTensorSquare_sg1893

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [6,5,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3655 _root_.OAI.UniversalTensorSquare.sg1893

end UniversalTensorSquare
end
end OAI
