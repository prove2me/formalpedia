-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:40.430055+00:00
-- url     : https://prove2.me/submissions/dbdc1145-5085-4f4c-a171-251bf2423b79

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_6a.hex_8a.Thm_OAI_UniversalTensorSquare_sg562
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg18245

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,2,1] [5,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg562
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18245

end UniversalTensorSquare
end
end OAI
