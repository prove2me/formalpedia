-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15774
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.676798+00:00
-- url     : https://prove2.me/submissions/77db54ee-dda5-426d-bd30-3f36b7af24c4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_45.hex_3d.Thm_OAI_UniversalTensorSquare_sg3726
import Theorems.hex_22.hex_2f.Thm_OAI_UniversalTensorSquare_sg4041

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,4,3,2,1,1,1,1,1,1,1,1,1] [7,7,6,6,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3726 _root_.OAI.UniversalTensorSquare.sg4041

end UniversalTensorSquare
end
end OAI
