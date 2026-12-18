-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41169
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:49.387364+00:00
-- url     : https://prove2.me/submissions/fc087da9-f1be-4fad-a995-0e0baf440ae3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_dd.hex_b5.Thm_OAI_UniversalTensorSquare_sg14434
import Theorems.hex_f7.hex_8e.Thm_OAI_UniversalTensorSquare_sg18282

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,8,8,3,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [10,6,5,5,5] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg14434
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18282

end UniversalTensorSquare
end
end OAI
