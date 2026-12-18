-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7968
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.738547+00:00
-- url     : https://prove2.me/submissions/5c21911d-b660-47be-902d-c7c2f06cd40c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_9b.Thm_OAI_UniversalTensorSquare_sg748
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,7,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg748 _root_.OAI.UniversalTensorSquare.sg838

end UniversalTensorSquare
end
end OAI
