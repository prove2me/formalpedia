-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11962
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:04.922481+00:00
-- url     : https://prove2.me/submissions/f8cb60a5-73ee-4acc-9469-d77d49396085

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_0e.Thm_OAI_UniversalTensorSquare_sg248
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_f7.hex_cd.Thm_OAI_UniversalTensorSquare_sg2046

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,3,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [9,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg248 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2046

end UniversalTensorSquare
end
end OAI
