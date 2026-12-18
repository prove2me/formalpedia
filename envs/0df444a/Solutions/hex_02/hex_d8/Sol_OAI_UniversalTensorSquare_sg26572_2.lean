-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26572
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:31.666656+00:00
-- url     : https://prove2.me/submissions/a01c40a3-2a48-4b45-8930-0aa1ff64cce0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_31.hex_3d.Thm_OAI_UniversalTensorSquare_sg5495
import Theorems.hex_2b.hex_02.Thm_OAI_UniversalTensorSquare_sg6907

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,3,3,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [10,6,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg5495
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6907

end UniversalTensorSquare
end
end OAI
