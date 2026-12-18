-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:53.335483+00:00
-- url     : https://prove2.me/submissions/9db0d66c-c02c-41da-8663-60b1d4e9cd2b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_72.hex_f7.Thm_OAI_UniversalTensorSquare_sg5533
import Theorems.hex_51.hex_cb.Thm_OAI_UniversalTensorSquare_sg9510

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,5,3,3,3,2,1,1,1,1] := by
  have h12 : RowSquare [6,6,2,1,1,1,1,1,1,1] [7,3,3,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5533
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9510

end UniversalTensorSquare
end
end OAI
