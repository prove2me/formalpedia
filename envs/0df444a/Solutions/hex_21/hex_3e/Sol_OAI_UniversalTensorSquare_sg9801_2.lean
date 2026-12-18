-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9801
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:59.851636+00:00
-- url     : https://prove2.me/submissions/55b05f7f-8aba-416b-a73a-01bf85a64849

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,4,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1767 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
