-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24879
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:21.787483+00:00
-- url     : https://prove2.me/submissions/ef5085d0-356b-42fb-ad50-aefda8fb82f2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_c4.hex_b1.Thm_OAI_UniversalTensorSquare_sg5276
import Theorems.hex_e2.hex_4d.Thm_OAI_UniversalTensorSquare_sg9697

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,5,3,3,3,2,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [7,5,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5276
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9697

end UniversalTensorSquare
end
end OAI
