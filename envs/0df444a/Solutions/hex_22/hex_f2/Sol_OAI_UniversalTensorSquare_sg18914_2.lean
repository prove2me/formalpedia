-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18914
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:06.848071+00:00
-- url     : https://prove2.me/submissions/8423e447-d9ff-47b6-8645-efb34e926309

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_cd.Thm_OAI_UniversalTensorSquare_sg6471
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,4,3,2,2,1,1,1,1,1,1,1] [3,3,3,3,3,3,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6471 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI
