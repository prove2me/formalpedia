-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40640
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:36.564484+00:00
-- url     : https://prove2.me/submissions/f0043971-00e6-4570-b974-6026f12fb145

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_d8.hex_0c.Thm_OAI_UniversalTensorSquare_sg17390

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,7,6,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17390

end UniversalTensorSquare
end
end OAI
