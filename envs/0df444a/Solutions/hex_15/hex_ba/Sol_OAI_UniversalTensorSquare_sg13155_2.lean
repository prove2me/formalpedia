-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:34.76897+00:00
-- url     : https://prove2.me/submissions/8a373f3a-e900-49de-bd02-bde5ced06036

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_92.Thm_OAI_UniversalTensorSquare_sg1638
import Theorems.hex_49.hex_76.Thm_OAI_UniversalTensorSquare_sg2552

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,4,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1638 _root_.OAI.UniversalTensorSquare.sg2552

end UniversalTensorSquare
end
end OAI
