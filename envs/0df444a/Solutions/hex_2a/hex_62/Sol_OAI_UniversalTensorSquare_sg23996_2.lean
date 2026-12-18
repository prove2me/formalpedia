-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23996
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:31.577548+00:00
-- url     : https://prove2.me/submissions/38711ac9-e28b-4fee-a813-699747c29a2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_0b.hex_fa.Thm_OAI_UniversalTensorSquare_sg9873

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,4,4,4,4,3,3,3,3] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [4,4,4,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9873

end UniversalTensorSquare
end
end OAI
