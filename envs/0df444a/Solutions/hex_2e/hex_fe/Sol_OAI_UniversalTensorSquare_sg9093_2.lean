-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9093
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:40.243212+00:00
-- url     : https://prove2.me/submissions/ef80fd4a-efaa-4aa2-a416-df6c3388726b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f3.hex_9a.Thm_OAI_UniversalTensorSquare_sg548
import Theorems.hex_79.hex_84.Thm_OAI_UniversalTensorSquare_sg2379

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [6,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg548 _root_.OAI.UniversalTensorSquare.sg2379

end UniversalTensorSquare
end
end OAI
