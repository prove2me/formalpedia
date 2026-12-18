-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24897
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:36:34.716791+00:00
-- url     : https://prove2.me/submissions/ab461a2a-6ac8-47db-9838-34926fac0833

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_cb.hex_2f.Thm_OAI_UniversalTensorSquare_sg9253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,5,4,3,3,2,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [5,4,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9253

end UniversalTensorSquare
end
end OAI
