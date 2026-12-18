-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26717
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:21.183741+00:00
-- url     : https://prove2.me/submissions/9ccb2f75-425c-4d6d-9754-8ecae5137272

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_c2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8995

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,6,3,3,3,1,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [7,3,3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5579 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8995

end UniversalTensorSquare
end
end OAI
