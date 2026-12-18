-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25182
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:38.169915+00:00
-- url     : https://prove2.me/submissions/fe3d871b-bcd0-49ef-9d70-13c82150b215

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_df.hex_76.Thm_OAI_UniversalTensorSquare_sg7240
import Theorems.hex_f4.hex_a4.Thm_OAI_UniversalTensorSquare_sg5856

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,3,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [8,4,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg7240
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5856

end UniversalTensorSquare
end
end OAI
