-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31322
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:03.847242+00:00
-- url     : https://prove2.me/submissions/3fabba7c-f883-42a4-a7b4-314da7206f58

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_17.hex_76.Thm_OAI_UniversalTensorSquare_sg11499

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,5,5,3,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1] [11,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg718
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11499

end UniversalTensorSquare
end
end OAI
