-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36682
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:23.560845+00:00
-- url     : https://prove2.me/submissions/3418c946-efd6-4e40-83e1-2b1dd0afac68

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_d8.hex_0c.Thm_OAI_UniversalTensorSquare_sg17390

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,6,6,5,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17390

end UniversalTensorSquare
end
end OAI
