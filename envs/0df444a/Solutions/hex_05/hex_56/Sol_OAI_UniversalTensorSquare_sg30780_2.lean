-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30780
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:17.255655+00:00
-- url     : https://prove2.me/submissions/f34450b2-55cf-421f-80c0-d54f7f74035a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_41.hex_3e.Thm_OAI_UniversalTensorSquare_sg5360
import Theorems.hex_00.hex_4c.Thm_OAI_UniversalTensorSquare_sg10366

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,3,3,2,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [9,3,2,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5360
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10366

end UniversalTensorSquare
end
end OAI
