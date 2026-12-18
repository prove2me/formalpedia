-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20592
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:19.999483+00:00
-- url     : https://prove2.me/submissions/4e834e1d-ef4d-48f5-890e-abc7d57c2fbd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_0b.Thm_OAI_UniversalTensorSquare_sg435
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,4,3,2,2,2,1,1] [9,9,4,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg435 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6151

end UniversalTensorSquare
end
end OAI
