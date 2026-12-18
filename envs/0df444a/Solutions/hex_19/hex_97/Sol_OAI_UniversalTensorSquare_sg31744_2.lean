-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31744
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:07.034883+00:00
-- url     : https://prove2.me/submissions/e71c9521-98a6-41b1-b24d-c46d7ea53d1b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_6b.hex_37.Thm_OAI_UniversalTensorSquare_sg5854

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,8,6,3,3,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [6,5,4,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg8666
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5854

end UniversalTensorSquare
end
end OAI
