-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:17.871487+00:00
-- url     : https://prove2.me/submissions/0d9ab516-567d-4886-b1fc-714a04c90302

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877
import Theorems.hex_ab.hex_e0.Thm_OAI_UniversalTensorSquare_sg15535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [4,3,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg877
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15535

end UniversalTensorSquare
end
end OAI
