-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36953
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:37.864563+00:00
-- url     : https://prove2.me/submissions/25fb4ca3-be4c-4882-938a-c8943c06a257

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_e7.Thm_OAI_UniversalTensorSquare_sg287
import Theorems.hex_8f.hex_58.Thm_OAI_UniversalTensorSquare_sg11208
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,7,4,4,3,2,2,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [9,6,5,4,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg287 _root_.OAI.UniversalTensorSquare.sg11208
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18286

end UniversalTensorSquare
end
end OAI
