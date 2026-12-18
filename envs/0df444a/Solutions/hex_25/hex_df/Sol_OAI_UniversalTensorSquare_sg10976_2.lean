-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10976
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:00.682541+00:00
-- url     : https://prove2.me/submissions/6d7de38d-9b92-462f-be28-ec7d24eb4fb9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f6.hex_c6.Thm_OAI_UniversalTensorSquare_sg1639
import Theorems.hex_9f.hex_5c.Thm_OAI_UniversalTensorSquare_sg776

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [7,6,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1639 _root_.OAI.UniversalTensorSquare.sg776

end UniversalTensorSquare
end
end OAI
