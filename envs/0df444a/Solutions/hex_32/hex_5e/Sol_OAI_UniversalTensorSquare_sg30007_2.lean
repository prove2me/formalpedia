-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:35.840623+00:00
-- url     : https://prove2.me/submissions/3d587764-b07d-46c7-aaf9-b81d2c988902

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_9d.hex_90.Thm_OAI_UniversalTensorSquare_sg6900
import Theorems.hex_41.hex_2c.Thm_OAI_UniversalTensorSquare_sg8525

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,3,2,2,2,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [7,5,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6900
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8525

end UniversalTensorSquare
end
end OAI
