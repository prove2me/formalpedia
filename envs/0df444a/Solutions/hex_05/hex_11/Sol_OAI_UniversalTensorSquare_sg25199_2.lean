-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25199
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:31.139682+00:00
-- url     : https://prove2.me/submissions/7992123a-86bf-4a31-9058-a6066cf5339e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_1f.hex_d0.Thm_OAI_UniversalTensorSquare_sg6922

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,4,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [7,5,3,3,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5275 _root_.OAI.UniversalTensorSquare.sg32
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6922

end UniversalTensorSquare
end
end OAI
