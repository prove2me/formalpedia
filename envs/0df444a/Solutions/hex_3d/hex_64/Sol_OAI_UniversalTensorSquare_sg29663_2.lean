-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29663
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:21.734617+00:00
-- url     : https://prove2.me/submissions/554f5174-84fb-4ca6-b4e7-86d7ed83e446

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_2e.hex_1a.Thm_OAI_UniversalTensorSquare_sg960
import Theorems.hex_1d.hex_69.Thm_OAI_UniversalTensorSquare_sg11268

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,4,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,2,2,1,1,1,1,1,1] [12,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg718 _root_.OAI.UniversalTensorSquare.sg960
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11268

end UniversalTensorSquare
end
end OAI
