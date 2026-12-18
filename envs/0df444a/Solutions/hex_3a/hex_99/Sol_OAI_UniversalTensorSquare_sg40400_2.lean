-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40400
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:19.38498+00:00
-- url     : https://prove2.me/submissions/f6b8d4e8-cd2c-4f34-b153-28f768daa12b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_d6.hex_be.Thm_OAI_UniversalTensorSquare_sg14640
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,7,5,5,5,5,4,4,2,2,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,6,6,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg14640
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20640

end UniversalTensorSquare
end
end OAI
