-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24493
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:40.092461+00:00
-- url     : https://prove2.me/submissions/2943bac1-a49d-482d-80d8-9862e83e2263

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_d1.hex_e9.Thm_OAI_UniversalTensorSquare_sg5444
import Theorems.hex_52.hex_1f.Thm_OAI_UniversalTensorSquare_sg9215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,4,4,4,3,3,3,2,2,2] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [6,6,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5444
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9215

end UniversalTensorSquare
end
end OAI
