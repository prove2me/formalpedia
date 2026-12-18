-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36752
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:49.277515+00:00
-- url     : https://prove2.me/submissions/a4f31abd-a8b8-40c6-a0a3-1c138229d5de

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_3a.hex_c6.Thm_OAI_UniversalTensorSquare_sg17428

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,7,6,6,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17428

end UniversalTensorSquare
end
end OAI
